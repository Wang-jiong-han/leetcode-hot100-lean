import Std

/-!
Executable mathematical model of three_sum.py.
Python's `seen` set implements `prefixValues` membership; Python's `emitted`
set implements `eraseDups`. Both preserve first-occurrence output order.
No claim is made that Lean parses or verifies the Python source itself.
-/
namespace ThreeSum

abbrev Triple := Int × Int × Int

def prefixValues (nums : Array Int) (i : Fin nums.size) (bound : Nat) : List Int :=
  ((List.finRange nums.size).filter fun k => k.val < bound && k != i).map
    fun k => nums[k]

theorem mem_prefixValues (nums : Array Int) (i : Fin nums.size) (bound : Nat)
    (c : Int) :
    c ∈ prefixValues nums i bound ↔
      ∃ k : Fin nums.size, k.val < bound ∧ k ≠ i ∧ nums[k] = c := by
  simp [prefixValues, and_assoc]

-- Loop invariant: empty initially, then insert nums[j] unless j = i.
theorem prefix_initial (nums : Array Int) (i : Fin nums.size) (c : Int) :
    c ∉ prefixValues nums i 0 := by
  simp [mem_prefixValues]

theorem prefix_step (nums : Array Int) (i j : Fin nums.size) (c : Int) :
    c ∈ prefixValues nums i (j.val + 1) ↔
      c ∈ prefixValues nums i j.val ∨ (j ≠ i ∧ nums[j] = c) := by
  simp only [mem_prefixValues]
  constructor
  · rintro ⟨k, hk, hki, hc⟩
    by_cases h : k.val < j.val
    · exact Or.inl ⟨k, h, hki, hc⟩
    · have heq : k = j := Fin.ext (by omega)
      subst k
      exact Or.inr ⟨hki, hc⟩
  · rintro (⟨k, hk, hki, hc⟩ | ⟨hji, hc⟩)
    · exact ⟨k, by omega, hki, hc⟩
    · exact ⟨j, by omega, hji, hc⟩

def normalized (a b c : Int) : Triple := (a, min b c, max b c)

def accepts (nums : Array Int) (i j : Fin nums.size) : Prop :=
  i ≠ j ∧ nums[i] ≤ nums[j] ∧ nums[i] ≤ -nums[i] - nums[j] ∧
    (-nums[i] - nums[j]) ∈ prefixValues nums i j.val

instance (nums : Array Int) (i j : Fin nums.size) : Decidable (accepts nums i j) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def candidates (nums : Array Int) : List Triple :=
  (List.finRange nums.size).flatMap fun i =>
    (List.finRange nums.size).flatMap fun j =>
      if accepts nums i j then
        [normalized nums[i] nums[j] (-nums[i] - nums[j])]
      else []

def threeSum (nums : Array Int) : List Triple :=
  (candidates nums).eraseDups

def emit (nums : Array Int) (i j : Fin nums.size) (seen : List Int) : List Triple :=
  if i ≠ j ∧ nums[i] ≤ nums[j] ∧ nums[i] ≤ -nums[i] - nums[j] ∧
      (-nums[i] - nums[j]) ∈ seen then
    [normalized nums[i] nums[j] (-nums[i] - nums[j])]
  else []

-- Stateful inner loop, matching Python's seen.add(b) after each check.
def scan (nums : Array Int) (i : Fin nums.size) (cursor : Nat)
    (seen : List Int) : List Triple :=
  if h : cursor < nums.size then
    let j : Fin nums.size := ⟨cursor, h⟩
    emit nums i j seen ++
      scan nums i (cursor + 1) (if j = i then seen else nums[j] :: seen)
  else []
termination_by nums.size - cursor

theorem mem_emit (nums : Array Int) (i j : Fin nums.size)
    (seen : List Int) (t : Triple)
    (hs : ∀ c, c ∈ seen ↔ c ∈ prefixValues nums i j.val) :
    t ∈ emit nums i j seen ↔ accepts nums i j ∧
      normalized nums[i] nums[j] (-nums[i] - nums[j]) = t := by
  simp [emit, accepts, hs, eq_comm]

-- The invariant is quantified over every integer, not just a particular target.
theorem mem_scan (nums : Array Int) (i : Fin nums.size) (cursor : Nat)
    (seen : List Int) (t : Triple)
    (hs : ∀ c, c ∈ seen ↔ c ∈ prefixValues nums i cursor) :
    t ∈ scan nums i cursor seen ↔
      ∃ j : Fin nums.size, cursor ≤ j.val ∧ accepts nums i j ∧
        normalized nums[i] nums[j] (-nums[i] - nums[j]) = t := by
  rw [scan]
  split
  next h =>
    let j : Fin nums.size := ⟨cursor, h⟩
    have hs' : ∀ c, c ∈ (if j = i then seen else nums[j] :: seen) ↔
        c ∈ prefixValues nums i (cursor + 1) := by
      intro c
      have hs_j : c ∈ seen ↔ c ∈ prefixValues nums i j.val := hs c
      rw [show cursor + 1 = j.val + 1 from rfl, prefix_step]
      by_cases hji : j = i
      · simpa [hji] using hs_j
      · simp [hji, hs_j, eq_comm, or_comm]
    have ih := mem_scan nums i (cursor + 1)
      (if j = i then seen else nums[j] :: seen) t hs'
    change t ∈ emit nums i j seen ++
      scan nums i (cursor + 1) (if j = i then seen else nums[j] :: seen) ↔ _
    rw [List.mem_append, mem_emit nums i j seen t hs, ih]
    constructor
    · rintro (⟨ha, ht⟩ | ⟨k, hk, ha, ht⟩)
      · exact ⟨j, Nat.le_refl _, ha, ht⟩
      · exact ⟨k, by omega, ha, ht⟩
    · rintro ⟨k, hk, ha, ht⟩
      by_cases heq : k.val = cursor
      · have hkj : k = j := Fin.ext heq
        subst k
        exact Or.inl ⟨ha, ht⟩
      · exact Or.inr ⟨k, by omega, ha, ht⟩
  next h =>
    simp only [List.not_mem_nil, false_iff, not_exists, not_and]
    intro j hj
    have := j.isLt
    omega
termination_by nums.size - cursor

def run (nums : Array Int) : List Triple :=
  ((List.finRange nums.size).flatMap fun i => scan nums i 0 []).eraseDups

-- Specification independent of how the algorithm searches.
-- A sorted representative of a zero-sum triple at three distinct indices.
def Valid (nums : Array Int) (t : Triple) : Prop :=
  t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = 0 ∧
    ∃ i j k : Fin nums.size,
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      nums[i] = t.1 ∧ nums[j] = t.2.1 ∧ nums[k] = t.2.2

theorem mem_threeSum (nums : Array Int) (t : Triple) :
    t ∈ threeSum nums ↔
      ∃ i j : Fin nums.size, accepts nums i j ∧
        normalized nums[i] nums[j] (-nums[i] - nums[j]) = t := by
  simp [threeSum, candidates, List.mem_flatMap, eq_comm]

theorem implementation_refines_model (nums : Array Int) (t : Triple) :
    t ∈ run nums ↔ t ∈ threeSum nums := by
  have hs (i : Fin nums.size) :
      ∀ c, c ∈ ([] : List Int) ↔ c ∈ prefixValues nums i 0 := by
    intro c
    simp [prefix_initial]
  simp only [run, List.mem_eraseDups, List.mem_flatMap, List.mem_finRange, true_and]
  rw [mem_threeSum]
  constructor
  · rintro ⟨i, ht⟩
    obtain ⟨j, _, ha, he⟩ := (mem_scan nums i 0 [] t (hs i)).mp ht
    exact ⟨i, j, ha, he⟩
  · rintro ⟨i, j, ha, he⟩
    exact ⟨i, (mem_scan nums i 0 [] t (hs i)).mpr ⟨j, Nat.zero_le _, ha, he⟩⟩

theorem sound (nums : Array Int) (t : Triple)
    (ht : t ∈ threeSum nums) : Valid nums t := by
  obtain ⟨i, j, ⟨hij, hab, hac, hseen⟩, rfl⟩ := (mem_threeSum nums t).mp ht
  obtain ⟨k, hkj, hki, hc⟩ := (mem_prefixValues _ _ _ _).mp hseen
  have hik : i ≠ k := Ne.symm hki
  have hjk : j ≠ k := by intro h; subst k; omega
  by_cases hbc : nums[j] ≤ -nums[i] - nums[j]
  · simp only [normalized, Int.min_eq_left hbc, Int.max_eq_right hbc, Valid]
    exact ⟨hab, hbc, by omega, i, j, k, hij, hik, hjk, rfl, rfl, hc⟩
  · have hcb : -nums[i] - nums[j] ≤ nums[j] := by omega
    simp only [normalized, Int.min_eq_right hcb, Int.max_eq_left hcb, Valid]
    exact ⟨hac, hcb, by omega, i, k, j, hik, hij, Ne.symm hjk, rfl, hc, rfl⟩

theorem complete (nums : Array Int) (t : Triple)
    (ht : Valid nums t) : t ∈ threeSum nums := by
  rcases t with ⟨a, b, c⟩
  obtain ⟨hab, hbc, hsum, i, j, k, hij, hik, hjk, hi, hj, hk⟩ := ht
  dsimp only at hab hbc hsum hi hj hk
  apply (mem_threeSum nums _).mpr
  by_cases hkj : k.val < j.val
  · refine ⟨i, j, ?_, ?_⟩
    · refine ⟨hij, by omega, by omega, ?_⟩
      apply (mem_prefixValues _ _ _ _).mpr
      exact ⟨k, hkj, Ne.symm hik, by omega⟩
    · have hc : -a - b = c := by omega
      simp only [normalized, hc, hi, hj, Int.min_eq_left hbc, Int.max_eq_right hbc]
  · have hjk' : j.val < k.val := by
      have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
      omega
    refine ⟨i, k, ?_, ?_⟩
    · refine ⟨hik, by omega, by omega, ?_⟩
      apply (mem_prefixValues _ _ _ _).mpr
      exact ⟨j, hjk', Ne.symm hij, by omega⟩
    · have hb : -a - c = b := by omega
      simp only [normalized, hb, hi, hk, Int.min_eq_right hbc, Int.max_eq_left hbc]

theorem correct (nums : Array Int) (t : Triple) :
    t ∈ threeSum nums ↔ Valid nums t :=
  ⟨sound nums t, complete nums t⟩

private theorem eraseDups_nodup (xs : List Triple) : xs.eraseDups.Nodup := by
  match xs with
  | [] => exact List.nodup_nil
  | a :: rest =>
    rw [List.eraseDups_cons, List.nodup_cons]
    constructor
    · simp
    · exact eraseDups_nodup (rest.filter fun b => !b == a)
termination_by xs.length
decreasing_by
  have := List.length_filter_le (fun b : Triple => !b == a) rest
  simp only [List.length_cons]
  omega

theorem no_duplicates (nums : Array Int) : (threeSum nums).Nodup :=
  eraseDups_nodup (candidates nums)

theorem full_correctness (nums : Array Int) :
    (threeSum nums).Nodup ∧ ∀ t, t ∈ threeSum nums ↔ Valid nums t :=
  ⟨no_duplicates nums, correct nums⟩

-- Final theorem for the stateful implementation, for all finite integer arrays.
theorem implementation_correct (nums : Array Int) :
    (run nums).Nodup ∧ ∀ t, t ∈ run nums ↔ Valid nums t := by
  refine ⟨eraseDups_nodup _, ?_⟩
  intro t
  exact (implementation_refines_model nums t).trans (correct nums t)

end ThreeSum

