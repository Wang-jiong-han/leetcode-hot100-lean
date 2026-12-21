import CodewithProve.Hot100.Recency
namespace Hot100.P300
abbrev Seq := List Int
-- At length k+1 keep the greatest possible first value, scanning
-- right to left. It exceeds t exactly when a witness lies above t.
def Above (a : Seq) (k : Nat) (t : Int) :=
  ∃ s : Seq, s.Sublist a ∧ s.length = k+1 ∧ s.Pairwise (· < ·) ∧ ∀ y ∈ s, t < y
def read (b : Array Int) (k : Nat) := b[k]?.getD 0
def Index (a : Seq) (b : Array Int) :=
  ∀ k t, Above a k t ↔ k < b.size ∧ t < read b k
theorem shorter {a : Seq} {k i : Nat} {t : Int} (h : Above a k t) (hi : i ≤ k) :
    Above a i t := by
  obtain ⟨s,d,e,p,u⟩ := h
  exact ⟨s.take (i+1),(List.take_sublist ..).trans d,by simp [e];omega,p.take,
    fun y hy => u y ((List.take_prefix ..).mem hy)⟩

def place (b : Array Int) (x : Int) := boundary (fun i => decide (x < read b i)) b.size
theorem threshold {a : Seq} {b : Array Int} (h : Index a b) (x : Int) :
    (place b x).1 ≤ b.size ∧ ∀ k, Above a k x ↔ k < (place b x).1 := by
  have cut : CutAt (fun i => decide (x < read b i)) b.size (place b x).1 :=
    boundary_ok _ _ (by
      intro i j le hj e
      have u := shorter ((h j x).mpr ⟨hj,of_decide_eq_true e⟩) le
      exact decide_eq_true ((h i x).mp u).2)
  have hl := cut.1
  refine ⟨hl,?_⟩
  intro k
  rw [h]
  by_cases he : k < b.size
  · simpa [he] using cut.2 k he
  · omega

theorem changeHead {a : Seq} {b : Array Int} (h : Index a b) (x t : Int) (k : Nat) :
    Above (x::a) k t ↔ Above a k t ∨ (t < x ∧ k ≤ (place b x).1) := by
  have e := (threshold h x).2
  constructor
  · rintro ⟨s,d,l,p,u⟩
    rcases List.sublist_cons_iff.mp d with q|⟨r,rfl,q⟩
    · exact .inl ⟨s,q,l,p,u⟩
    refine .inr ⟨u x (by simp),?_⟩
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨g,v⟩ := List.pairwise_cons.mp p
      exact (e k).mp ⟨r,q,by simpa using l,v,g⟩
  · rintro (⟨s,d,l,p,u⟩|⟨lt,he⟩)
    · exact ⟨s,d.cons x,l,p,u⟩
    cases k with
    | zero => exact ⟨[x],by simp [lt]⟩
    | succ k =>
      obtain ⟨s,d,l,p,u⟩ := (e k).mpr he
      refine ⟨x::s,d.cons_cons x,by simp [l],List.pairwise_cons.mpr ⟨u,p⟩,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact lt
      · exact Int.lt_trans lt (u _ hy)

def write (b : Array Int) (i : Nat) (x : Int) :=
  if i = b.size then b.push x else b.setIfInBounds i x

theorem write_ok (b : Array Int) (i : Nat) (x : Int) (hi : i ≤ b.size) :
    (write b i x).size ≤ b.size+1 ∧
    (∀ k t, k < (write b i x).size ∧ t < read (write b i x) k ↔
      if k = i then t < x else k < b.size ∧ t < read b k) := by
  unfold write
  split
  · subst i
    simp only [Array.size_push,read,Array.getElem?_push]
    refine ⟨by omega,?_⟩
    intro k t
    by_cases e : k = b.size <;> simp [e] <;> omega
  · simp only [Array.size_setIfInBounds,read,Array.getElem?_setIfInBounds]
    refine ⟨by omega,?_⟩
    intro k t
    by_cases e : k = i
    · simp [e,show i < b.size by omega]
    · simp [e,Ne.symm e]

theorem maintain {a : Seq} {b : Array Int} (h : Index a b) (x : Int) :
    Index (x::a) (write b (place b x).1 x) := by
  intro k t
  obtain ⟨hl,e⟩ := threshold h x
  rw [changeHead h, (write_ok _ _ _ hl).2,h]
  have cut := e k
  rw [h] at cut
  split <;> omega

def slots : Seq → Array Int × Nat
  | [] => (#[],2)
  | x::xs =>
    let z := slots xs
    let i := place z.1 x
    (write z.1 i.1 x,z.2+14*i.2+12)

theorem slots_ok (a : Seq) (q : Nat) (hq : a.length < 2^q) :
    Index a (slots a).1 ∧ (slots a).1.size ≤ a.length ∧
    (slots a).2 ≤ a.length*(14*q+12)+2 := by
  induction a with
  | nil => simp [Index,Above,slots]
  | cons x xs ih =>
    rw [List.length_cons] at hq
    obtain ⟨h,l,w⟩ := ih (by omega)
    have cut := (threshold h x).1
    have c : (place (slots xs).1 x).2 ≤ q := P35.bisect_cost _ _ _ _ (by omega)
    simp only [slots,List.length_cons,Nat.succ_mul xs.length]
    exact ⟨maintain h x,Nat.le_trans (write_ok _ _ _ cut).1 (by omega),by omega⟩

def fast (a : Seq) := ((slots a).1.size,(slots a).2+1)
theorem verified (a : Seq) (q : Nat) (hq : a.length < 2^q) :
    (∃ s : Seq, s.Sublist a ∧ s.Pairwise (· < ·) ∧ s.length = (fast a).1) ∧
    (∀ s : Seq, s.Sublist a → s.Pairwise (· < ·) → s.length ≤ (fast a).1) ∧
    (fast a).2 ≤ a.length*(14*q+12)+3 := by
  obtain ⟨h,_,w⟩ := slots_ok a q hq
  simp only [fast]
  refine ⟨?_,?_,by omega⟩
  · cases e : (slots a).1.size with
    | zero => exact ⟨[],by simp⟩
    | succ k =>
      obtain ⟨s,d,l,p,_⟩ := (h k (read (slots a).1 k-1)).mpr ⟨by omega,by omega⟩
      exact ⟨s,d,p,l⟩
  · intro s d p
    cases s with
    | nil => simp
    | cons x xs =>
      have u : Above a xs.length (x-1) := by
        refine ⟨x::xs,d,rfl,p,?_⟩
        intro y hy
        have := (List.pairwise_cons.mp p).1
        simp at hy;grind
      exact ((h ..).mp u).1
#guard (fast [10,9,2,5,3,7,101,18]).1 == 4
end Hot100.P300
