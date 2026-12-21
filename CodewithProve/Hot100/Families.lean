import CodewithProve.Hot100.Writes
namespace Hot100
open ThreeSum.DecisionLowerBound Probe

def binaryWords (n : Nat) := words [false,true] n
theorem packing (n : Nat) (f : List Bool → α) (out : List α)
    (inj : ∀ a b, f a = f b → a = b)
    (complete : ∀ xs : List Bool, xs.length = n → f xs ∈ out) :
    2^n ≤ out.length := by
  have sub : (binaryWords n).map f ⊆ out := by
    intro x hx
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp hx
    exact complete a ((mem_words ..).mp h).1
  have d : ((binaryWords n).map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply (words_unique [false,true] (by decide) n).imp
    exact fun h e => h (inj _ _ e)
  simpa [binaryWords] using d.length_le_of_subset sub

-- Fixed-length two-step paths RD or DR through each diagonal square.
def zig : List Bool → List Bool
  | [] => []
  | b::bs => b :: (!b) :: zig bs

theorem zig_inj (a b : List Bool) (h : zig a = zig b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [zig]
  | cons x xs ih =>
    cases b <;> simp_all [zig]
    grind

theorem P62.lower (n b : Nat)
    (fits : (run (n+1) (n+1)).1 < 2^b) : n < b := by
  have z (a : List Bool) : (zig a).length = 2*a.length ∧ (zig a).count true = a.length := by
    induction a with
    | nil => simp [zig]
    | cons x xs ih => cases x <;> simp [zig,ih.1,ih.2]; all_goals omega
  rw [correct] at fits
  have h : 2^n ≤ ((domain (n+1) (n+1)).filter (valid (n+1) (n+1))).length := by
    apply packing n zig _ zig_inj
    intro a ha
    obtain ⟨l,c⟩ := z a
    simp [valid,domain,mem_words,l,c,ha]; omega
  apply Classical.byContradiction
  intro he
  have := Nat.pow_le_pow_right (by decide : 2 > 0) (show b ≤ n by omega)
  omega

-- Inject each bit as either ()() or (()).
def brackets : List Bool → List Char
  | [] => []
  | b::bs => '(' :: (if b then '(' else ')') :: (if b then ')' else '(') :: ')' :: brackets bs

theorem br_inj (a b : List Bool) (h : brackets a = brackets b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [brackets]
  | cons x xs ih =>
    cases b with
    | nil => simp [brackets] at h
    | cons y ys => cases x <;> cases y <;> simp [brackets] at h <;> simp [ih _ h]

theorem br_valid (a : List Bool) : P20.Valid (brackets a) ∧
    (brackets a).length = 4*a.length := by
  have pair : P20.Mate '(' ')' := .inl ⟨rfl,rfl⟩
  induction a with
  | nil => exact ⟨.nil,rfl⟩
  | cons x xs ih =>
    constructor
    · cases x
      · exact .nest pair .nil (.nest pair .nil ih.1)
      · exact .nest (u := ['(',')']) pair (.nest pair .nil .nil) ih.1
    · simp [brackets,ih.2]; omega

theorem P22.lower (n w : Nat) (out : List (List Char))
    (ok : ∀ s, s ∈ out ↔ P20.Valid s ∧ s.length = 4*n)
    (writes : out.flatten.length ≤ w) : 2^n * (4*n) ≤ w := by
  have h := packing n brackets out br_inj (fun a ha =>
    (ok _).mpr ⟨(br_valid _).1,by rw [(br_valid ..).2,ha]⟩)
  rw [cell_count _ (4*n) (fun a ha => ((ok _).mp ha).2)] at writes
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) writes

-- Independent triples of courses. Edges A -> B and B -> C if the
-- cell is zero, otherwise A -> B and B -> A. No duplicate edges.
def schedule (x : Fin n → Int) :=
  ∃ rank : Nat → Nat, ∀ i : Fin n,
    rank (3*i.val) < rank (3*i.val+1) ∧
    rank (3*i.val+1) < rank (if x i = 0 then 3*i.val+2 else 3*i.val)

theorem P207.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔ ¬ schedule x)) : n ≤ q := by
  apply on_family t _ ok
  · exact fun h => h ⟨id,fun i => by simp [base]⟩
  · rintro p ⟨rank,h⟩
    have := h p
    simp [spike] at this
    omega

-- Singleton target 1. Distinct coin i+2 is replaced by 1 at most once.
theorem P322.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, (x = base n ∨ ∃ p, x = spike p) →
      (evaluate t x = true ↔ ∃ i : Fin n, (if x i = 0 then i.val+2 else 1) = 1)) : n ≤ q := by
  apply sensitive t
  · cases e : evaluate t (base n) with
    | false => rfl
    | true => have := (ok _ (.inl rfl)).mp e; simp [base] at this
  · intro p
    exact (ok _ (.inr ⟨p,rfl⟩)).mpr ⟨p,by simp [spike]⟩

-- The array has n+1 zeros and n ones. Flipping one of the first n
-- zeroes swaps the strict majority and also the unique most frequent item.
def votes (x : Fin n → Int) := 0 :: (cells x ++ List.replicate n 1)
theorem vote_gap (n : Nat) :
    (votes (base n)).count 0 = n+1 ∧ (votes (base n)).count 1 = n ∧
    ∀ p : Fin n, (votes (spike p)).count 0 = n ∧ (votes (spike p)).count 1 = n+1 := by
  refine ⟨by simp [votes,base_eq,zeros,List.count_replicate],
    by simp [votes,base_eq,zeros,List.count_replicate],?_⟩
  intro p
  obtain ⟨a,b,h,e⟩ := split_spike p
  simp [votes,e,zeros,List.count_replicate]; omega

theorem P169.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔
      (votes x).length < 2*(votes x).count 1)) : n ≤ q := by
  apply on_family t _ ok
  · rw [(vote_gap n).2.1]; simp [votes,cells]; omega
  · intro p; rw [((vote_gap n).2.2 p).2]; simp [votes,cells]; omega

theorem P347.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔
      (votes x).count 0 < (votes x).count 1)) : n ≤ q := by
  apply on_family t _ ok
  · rw [(vote_gap n).1,(vote_gap n).2.1]; omega
  · intro p; rw [((vote_gap n).2.2 p).1,((vote_gap n).2.2 p).2]; omega

-- [0,1,...,n] followed by a second copy of 1,...,n. One bit can
-- replace one item in the second copy with zero, shifting the singleton.
theorem exactlyOnce {α} [BEq α] [LawfulBEq α] {l : List α} {x : α} (d : l.Nodup)
    (m : x ∈ l) : l.count x = 1 := by
  have hp := List.perm_cons_erase m
  rw [hp.count_eq,List.count_cons,List.count_eq_zero_of_not_mem (d.not_mem_erase (a := x))]
  simp

def second (x : Fin n → Int) := List.ofFn fun i => if x i = 0 then i.val+1 else 0

theorem P136.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, (x = base n ∨ ∃ p, x = spike p) → (evaluate t x = true ↔
      ((List.range (n+1)) ++ second x).count 0 ≠ 1)) : n ≤ q := by
  apply sensitive t
  · have hm : 0 ∉ second (base n) := by simp [second,List.mem_ofFn,base]
    have c : (List.range (n+1)).count 0 = 1 :=
      exactlyOnce List.nodup_range (by simp)
    cases e : evaluate t (base n) with
    | false => rfl
    | true =>
      have := (ok _ (.inl rfl)).mp e
      simp [c,List.count_eq_zero_of_not_mem hm] at this
  · intro p
    apply (ok _ (.inr ⟨p,rfl⟩)).mpr
    have hm : 0 ∈ second (spike p) := List.mem_ofFn.mpr ⟨p,by simp [spike]⟩
    have := List.count_pos_iff.mpr hm
    have h0 : 0 < (List.range (n+1)).count 0 := List.count_pos_iff.mpr (by simp)
    rw [List.count_append]; omega

-- Bit probes for perfect squares. At the square (2^k)^2, changing
-- any one of the k low bits yields a value strictly below the next square.
theorem P279.lower {k q : Nat} (t : Machine k q)
    (ok : ∀ x, (x = base k ∨ ∃ p, x = spike p) →
      (evaluate t x = true ↔ ¬ ∃ y : Nat, y*y = 2^k*2^k +
        ((List.finRange k).map (fun i => (x i).toNat*2^i.val)).sum)) : k ≤ q := by
  apply sensitive t
  · cases e : evaluate t (base k) with
    | false => rfl
    | true =>
      apply False.elim
      apply (ok _ (.inl rfl)).mp e
      have z (l : List (Fin k)) : (l.map (fun _ => (0:Nat))).sum = 0 := by
        induction l <;> simp_all
      exact ⟨2^k,by simp [base,z]⟩
  · intro p
    apply (ok _ (.inr ⟨p,rfl⟩)).mpr
    have mass (l : List (Fin k)) :
        (l.map (fun i => (spike p i).toNat*2^i.val)).sum = l.count p * 2^p.val := by
      induction l with
      | nil => simp
      | cons i l ih =>
        by_cases h : i = p <;>
          simp only [List.map_cons,List.sum_cons,ih,List.count_cons] <;>
          simp [spike,h,Nat.add_mul,Nat.add_comm]
    rintro ⟨y,h⟩
    rw [mass,exactlyOnce (List.nodup_finRange _) (by simp),Nat.one_mul] at h
    have ht := Nat.pow_lt_pow_right (by decide : 1 < 2) p.isLt
    have hp : 0 < 2^p.val := Nat.two_pow_pos _
    by_cases he : y ≤ 2^k
    · have := Nat.mul_le_mul he he
      omega
    · have := Nat.mul_le_mul (show 2^k+1 ≤ y by omega) (show 2^k+1 ≤ y by omega)
      rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at this
      omega
end Hot100
