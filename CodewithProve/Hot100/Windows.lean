import CodewithProve.Hot100.Histogram
namespace Hot100.Slide
abbrev Text := List Char
abbrev Map := Std.HashMap Char Nat
def count (m : Map) (x : Char) := m[x]?.getD 0
def Represents (m : Map) (s : Text) := ∀ x, count m x = s.count x
def add (m : Map) (x : Char) := m.insert x (count m x+1)
def del (m : Map) (x : Char) := m.insert x (count m x-1)
def tab : Text → Map
  | [] => ∅
  | x::s => add (tab s) x
theorem recorded (s : Text) : Represents (tab s) s := by
  induction s with
  | nil => simp [Represents,count,tab]
  | cons x s ih =>
    unfold Represents count at *
    intro y; by_cases e : x = y <;>
      simp [tab,add,count,Std.HashMap.getElem?_insert,e,ih]

def Covers (t s : Text) := ∀ x, t.count x ≤ s.count x
def Fits (s t : Text) := ∃ p : Text, p <+: s ∧ p.Perm t
def includes (alpha : Text) (t m : Map) := alpha.all fun x => decide (count t x ≤ count m x)
theorem checks (alpha t w : Text) (m : Map) (letters : t ⊆ alpha) (hm : Represents m w) :
    includes alpha (tab t) m = true ↔ Covers t w := by
  have z := recorded t
  unfold Represents at hm z
  simp only [includes,List.all_eq_true,decide_eq_true_eq,hm,z]
  refine ⟨fun h x => ?_,fun h x _ => h x⟩
  by_cases hx : x ∈ t
  · exact h x (letters hx)
  · rw [List.count_eq_zero_of_not_mem hx];omega
theorem grows {t w s : Text} (h : Covers t w) (hs : w.Sublist s) : Covers t s :=
  fun x => Nat.le_trans (h x) (hs.count_le _)

-- A covering prefix of a permutation of the target is already the
-- whole permutation. This lets the same scan solve both questions.
theorem exact_cover (t w p : Text) (h : Covers t w) (hp : p.Perm t) (hw : w <+: p) : w = p := by
  obtain ⟨r,rfl⟩ := hw
  cases r with
  | nil => simp
  | cons x xs =>
    have he := List.perm_iff_count.mp hp x
    simp at he
    have := h x
    omega

theorem eq_counts (a b : Text) (h : Covers a b) (e : a.length = b.length) : b.Perm a := by
  induction a generalizing b with
  | nil => simp at e; simp;exact List.length_eq_zero_iff.mp e.symm
  | cons x a ih =>
    have hx := h x
    simp at hx
    have mem : x ∈ b := List.count_pos_iff.mp (by omega)
    have perm := List.perm_cons_erase mem
    apply perm.trans
    apply List.Perm.cons
    apply ih
    · intro y
      have := h y
      have q := List.perm_iff_count.mp perm y
      rw [List.count_cons] at this q
      omega
    · have := perm.length_eq
      simp at this e
      omega

structure Result where
  start : Nat
  len : Nat
  hits : List Nat
  time : Nat

def extract (s : Text) (r : Result) := (s.drop r.start).take r.len
def Best (s t : Text) (r : Result) :=
  (extract s r).length = r.len ∧
  (r.len > 0 → Covers t (extract s r)) ∧
  ∀ p : Text, p <:+: s → Covers t p → r.len > 0 ∧ r.len ≤ p.length
def Hits (s t : Text) (base : Nat) (r : Result) :=
  r.hits.Nodup ∧ ∀ i, i ∈ r.hits ↔ base ≤ i ∧ Fits (s.drop (i-base)) t

def fee (alpha : Text) := 10*alpha.length+30
def walk (alpha : Text) (pattern : Map) (k base : Nat) (s tail : Text)
    (m : Map) (n : Nat) : Result :=
  match s with
  | [] => ⟨0,0,[],3⟩
  | x::xs =>
    if includes alpha pattern m then
      let z := walk alpha pattern k (base+1) xs tail (del m x) (n-1)
      let better := z.len != 0 && z.len < n
      ⟨if better then z.start+1 else 0,if better then z.len else n,
        if n = k then base::z.hits else z.hits,z.time+fee alpha⟩
    else match tail with
      | [] => ⟨0,0,[],fee alpha⟩
      | y::ys =>
        let z := walk alpha pattern k base (x::xs) ys (add m y) (n+1)
        {z with time := z.time+fee alpha}
termination_by s.length+tail.length
decreasing_by all_goals simp

theorem noHit (s t : Text) (h : ¬Covers t s) (base time : Nat) :
    Best s t ⟨0,0,[],time⟩ ∧ Hits s t base ⟨0,0,[],time⟩ := by
  refine ⟨⟨by simp [extract],by simp,fun p hp cp => False.elim (h (grows cp hp.sublist))⟩,
    by simp,?_⟩
  intro i
  refine ⟨by simp,?_⟩
  rintro ⟨_,p,hp,e⟩
  have c : Covers t p := fun x => Nat.le_of_eq (List.perm_iff_count.mp e.symm x)
  exact False.elim (h (grows c (hp.sublist.trans (List.drop_sublist ..))))

def prepend (base n k w : Nat) (z : Result) : Result :=
  let better := z.len != 0 && z.len < n
  ⟨if better then z.start+1 else 0,if better then z.len else n,
    if n = k then base::z.hits else z.hits,z.time+w⟩

theorem headBest (x : Char) (s t w : Text) (base cost : Nat) (z : Result)
    (good : Best s t z) (hp : w <+: x::s) (hw : Covers t w) (pos : 0 < w.length)
    (min : ∀ p : Text, p <+: x::s → Covers t p → w.length ≤ p.length) :
    Best (x::s) t (prepend base w.length t.length cost z) := by
  obtain ⟨e,c,b⟩ := good
  have take := (List.prefix_iff_eq_take.mp hp).symm
  have opt (p : Text) (h : p <:+: x::s) (v : Covers t p) :
      w.length ≤ p.length ∨ (0 < z.len ∧ z.len ≤ p.length) := by
    rcases List.infix_cons_iff.mp h with h|h
    · exact .inl (min _ h v)
    · exact .inr (b _ h v)
  unfold Best prepend
  simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq]
  split
  · refine ⟨by simpa [extract] using e,by simpa [extract] using c,?_⟩
    intro p h v;have := opt p h v;omega
  · simp only [extract,List.drop_zero,take]
    exact ⟨trivial,fun _ => hw,fun p h v => by have := opt p h v;omega⟩
end Hot100.Slide
