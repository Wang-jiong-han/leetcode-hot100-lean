import CodewithProve.Hot100.Enumerate
namespace Hot100

namespace P56
-- Probe integer endpoints and intervening half-integers. This detects
-- spurious filling of the gap between [0,1] and [2,3].
def covers (a : List Interval) (z : Int) :=
  ∃ i ∈ a, 2*i.1 ≤ z ∧ z ≤ 2*i.2

def separated : List Interval → Prop
  | [] => True
  | i::is => i.1 ≤ i.2 ∧ (∀ j ∈ is, j.2 < i.1) ∧ separated is

def ready (s a : List Interval) :=
  ∀ i ∈ s, ∀ j ∈ a, i.1 ≤ j.1

theorem insert (s : List Interval) (x : Interval) (hs : separated s)
    (hx : x.1 ≤ x.2) (hle : ∀ i ∈ s, i.1 ≤ x.1) :
    separated (step s x) ∧ ∀ z, covers (step s x) z ↔ covers (x::s) z := by
  cases s with
  | nil => simp [step,separated,hx]
  | cons y ys =>
    obtain ⟨hy,hsep,hr⟩ := hs
    have le := hle y (by simp)
    rw [step]
    split
    · refine ⟨⟨hx,?_,hy,hsep,hr⟩,fun _ => Iff.rfl⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · assumption
      · have := hsep j hj; omega
    · refine ⟨⟨by simp only; omega,hsep,hr⟩,?_⟩
      intro z
      simp [covers]
      grind

theorem finish (s a : List Interval) (hs : separated s) (hr : ready s a)
    (ha : a.Pairwise (fun u v => u.1 ≤ v.1)) (valid : ∀ i ∈ a, i.1 ≤ i.2) :
    separated (drive step s a).1 ∧
    ∀ z, covers (drive step s a).1 z ↔ covers s z ∨ covers a z := by
  induction a generalizing s with
  | nil => simp [drive,covers,hs]
  | cons x a ih =>
    obtain ⟨hxa,ha⟩ := List.pairwise_cons.mp ha
    obtain ⟨hs',hc⟩ := insert s x hs (valid x (by simp)) (fun i hi => hr i hi x (by simp))
    have hr' : ready (step s x) a := by
      intro i hi j hj
      have he := hxa j hj
      have ht : ∀ t ∈ s, Prod.fst t ≤ j.1 := fun t h => hr t h j (by simp [hj])
      cases s with
      | nil => simp [step] at hi; subst i; exact he
      | cons y ys =>
        simp only [step] at hi
        split at hi <;> simp at hi ht <;> grind
    obtain ⟨post,eq⟩ := ih _ hs' hr' ha (fun i hi => valid i (by simp [hi]))
    simp only [drive]
    refine ⟨post,?_⟩
    intro z
    rw [eq,hc]
    simp [covers]
    grind

theorem union_correct (a : List Interval) (valid : ∀ i ∈ a, i.1 ≤ i.2) :
    separated (run a).1 ∧ ∀ z, covers (answer a) z ↔ covers a z := by
  have perm : (byStart a).Perm a := List.mergeSort_perm .. 
  have ord : (byStart a).Pairwise (fun u v => u.1 ≤ v.1) := by
    have h := List.pairwise_mergeSort (le := fun u v : Interval => decide (u.1 ≤ v.1))
      (by simp; intros; omega) (by simp; intros; omega) a
    simpa [byStart] using h
  obtain ⟨sep,eq⟩ := finish [] (byStart a) (by simp [separated]) (by simp [ready]) ord
    (fun i hi => valid i (perm.mem_iff.mp hi))
  refine ⟨sep,?_⟩
  intro z
  have rev : covers (answer a) z ↔ covers (run a).1 z := by simp [answer,covers]
  rw [rev,run,eq]
  simp [covers,perm.mem_iff]
end P56

namespace P2
theorem numberBound (a : List Nat) (h : ∀ d ∈ a, d < 10) : number a < 10^a.length := by
  induction a with
  | nil => simp [number]
  | cons x xs ih =>
    have := ih (fun d hd => h d (by simp [hd]))
    have := h x (by simp)
    rw [List.length_cons,Nat.pow_succ,number]
    omega

theorem length_bound (a b : List Nat) (ha : ∀ d ∈ a, d < 10) (hb : ∀ d ∈ b, d < 10) :
    (run a b).2 ≤ max a.length b.length + 1 := by
  apply cost
  have ua := Nat.lt_of_lt_of_le (numberBound a ha)
    (Nat.pow_le_pow_right (by decide) (Nat.le_max_left a.length b.length))
  have ub := Nat.lt_of_lt_of_le (numberBound b hb)
    (Nat.pow_le_pow_right (by decide) (Nat.le_max_right a.length b.length))
  rw [Nat.pow_succ]
  omega

theorem digit_range (n : Nat) : ∀ d ∈ (digits n).1, d < 10 := by
  rw [digits]
  split
  · simp_all
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | h
    · omega
    · exact digit_range (n/10) d h
termination_by n
decreasing_by omega
end P2

-- Reachability at a bounded number of synchronous four-neighbor rounds.
inductive Reached (m : List (List Nat)) (sources : List Nat) : Nat → Nat → Prop where
  | seed {i} : i ∈ sources → Reached m sources 0 i
  | later {n i} : i < m.flatten.length → m.flatten[i]? ≠ some 0 →
      Reached m sources n i → Reached m sources (n+1) i
  | move {n i j} : i < m.flatten.length → m.flatten[i]? ≠ some 0 →
      Reached m sources n j → neighbors (width m) i j = true →
      Reached m sources (n+1) i

theorem expand_iff (m : List (List Nat)) (sources : List Nat) (n i : Nat) :
    i ∈ expand m sources n ↔ Reached m sources n i := by
  induction n generalizing i with
  | zero =>
    constructor
    · exact .seed
    · intro h; cases h; assumption
  | succ n ih =>
    rw [expand,List.mem_filter,List.mem_range]
    simp only [Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,List.contains_iff_mem,
      List.any_eq_true,ih]
    constructor
    · rintro ⟨a,b,c | ⟨j,c,d⟩⟩
      · exact .later a b c
      · exact .move a b c d
    · intro h; cases h with
      | later a b c => exact ⟨a,b,.inl c⟩
      | move a b c d => exact ⟨a,b,.inr ⟨_,c,d⟩⟩
end Hot100
