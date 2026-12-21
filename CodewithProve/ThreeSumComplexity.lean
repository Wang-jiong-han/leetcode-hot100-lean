import CodewithProve.ThreeSum
import CodewithProve.ThreeSumLowerBound

/-!
Cost model: integer/RAM operations and abstract hash-set operations have bounded
unit cost. The counters charge all loop iterations and a conservative constant
per branch, including online deduplication for every emitted candidate.
Lists represent set semantics only: these are NOT running-time bounds for Lean's
linear List membership / eraseDups, nor a proof about CPython's hash table.
-/
namespace ThreeSum.Complexity

-- Value plus abstract charged work. The terminal loop test costs one unit.
def scanTimed (nums : Array Int) (i : Fin nums.size) (cursor : Nat)
    (seen : List Int) : List Triple × Nat :=
  if h : cursor < nums.size then
    let j : Fin nums.size := ⟨cursor, h⟩
    let hits := emit nums i j seen
    let tail := scanTimed nums i (cursor + 1)
      (if j = i then seen else nums[j] :: seen)
    (hits ++ tail.1, 2 + (if j = i then 0 else 20 + 4 * hits.length) + tail.2)
  else ([], 1)
termination_by nums.size - cursor

theorem scanTimed_value (nums : Array Int) (i : Fin nums.size) (cursor : Nat)
    (seen : List Int) : (scanTimed nums i cursor seen).1 = scan nums i cursor seen := by
  rw [scanTimed, scan]
  split
  next h =>
    simp only
    rw [scanTimed_value]
  next h => rfl
termination_by nums.size - cursor

theorem emit_length_le_one (nums : Array Int) (i j : Fin nums.size)
    (seen : List Int) : (emit nums i j seen).length ≤ 1 := by
  unfold emit
  split <;> simp

theorem scanTimed_cost_bound (nums : Array Int) (i : Fin nums.size) (cursor : Nat)
    (seen : List Int) :
    (scanTimed nums i cursor seen).2 ≤ 26 * (nums.size - cursor) + 1 := by
  rw [scanTimed]
  split
  next h =>
    let j : Fin nums.size := ⟨cursor, h⟩
    have ih := scanTimed_cost_bound nums i (cursor + 1)
      (if j = i then seen else nums[j] :: seen)
    have he := emit_length_le_one nums i j seen
    change 2 + (if j = i then 0 else 20 + 4 * (emit nums i j seen).length) +
      (scanTimed nums i (cursor + 1)
        (if j = i then seen else nums[j] :: seen)).2 ≤ _
    have hstep : (if j = i then 0 else 20 + 4 * (emit nums i j seen).length) ≤ 24 := by
      split <;> omega
    omega
  next h => simp
termination_by nums.size - cursor

def outerTimed (nums : Array Int) : List (Fin nums.size) → List Triple × Nat
  | [] => ([], 1)
  | i :: rest =>
    let row := scanTimed nums i 0 []
    let tail := outerTimed nums rest
    (row.1 ++ tail.1, 3 + row.2 + tail.2)

theorem outerTimed_value (nums : Array Int) (indices : List (Fin nums.size)) :
    (outerTimed nums indices).1 = indices.flatMap (fun i => scan nums i 0 []) := by
  induction indices with
  | nil => rfl
  | cons i rest ih => simp [outerTimed, scanTimed_value, ih]

theorem outerTimed_cost_bound (nums : Array Int) (indices : List (Fin nums.size)) :
    (outerTimed nums indices).2 ≤ indices.length * (26 * nums.size + 4) + 1 := by
  induction indices with
  | nil => simp [outerTimed]
  | cons i rest ih =>
    have hi := scanTimed_cost_bound nums i 0 []
    simp only [Nat.sub_zero] at hi
    simp only [outerTimed, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

-- Deduplication uses the already charged abstract emitted-set operations.
def runTimed (nums : Array Int) : List Triple × Nat :=
  let raw := outerTimed nums (List.finRange nums.size)
  (raw.1.eraseDups, raw.2 + 1)

theorem runTimed_value (nums : Array Int) : (runTimed nums).1 = run nums := by
  simp [runTimed, run, outerTimed_value]

def work (nums : Array Int) : Nat := (runTimed nums).2

theorem work_explicit_bound (nums : Array Int) :
    work nums ≤ 26 * (nums.size * nums.size) + 4 * nums.size + 2 := by
  have h := outerTimed_cost_bound nums (List.finRange nums.size)
  simp only [List.length_finRange] at h
  unfold work runTimed
  simp only
  simpa [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
    Nat.add_le_add_right h 1

-- An explicit definition of the asymptotic statement (no Mathlib needed).
def QuadraticUpper (T : Array Int → Nat) : Prop :=
  ∃ C N : Nat, ∀ nums, N ≤ nums.size → T nums ≤ C * (nums.size * nums.size)

theorem current_algorithm_quadratic_upper : QuadraticUpper work := by
  refine ⟨32, 1, ?_⟩
  intro nums hn
  have hb := work_explicit_bound nums
  have hsq : nums.size ≤ nums.size * nums.size := by
    simpa using Nat.mul_le_mul_left nums.size hn
  omega

theorem scanTimed_output_cost (nums : Array Int) (i : Fin nums.size) (cursor : Nat)
    (seen : List Int) :
    (scanTimed nums i cursor seen).1.length ≤ (scanTimed nums i cursor seen).2 := by
  rw [scanTimed]
  split
  next h =>
    let j : Fin nums.size := ⟨cursor, h⟩
    have ih := scanTimed_output_cost nums i (cursor + 1)
      (if j = i then seen else nums[j] :: seen)
    have he := emit_length_le_one nums i j seen
    change ((emit nums i j seen) ++ (scanTimed nums i (cursor + 1)
      (if j = i then seen else nums[j] :: seen)).1).length ≤
        2 + (if j = i then 0 else 20 + 4 * (emit nums i j seen).length) +
          (scanTimed nums i (cursor + 1) (if j = i then seen else nums[j] :: seen)).2
    rw [List.length_append]
    omega
  next h => simp
termination_by nums.size - cursor

theorem outerTimed_output_cost (nums : Array Int) (indices : List (Fin nums.size)) :
    (outerTimed nums indices).1.length ≤ (outerTimed nums indices).2 := by
  induction indices with
  | nil => simp [outerTimed]
  | cons i rest ih =>
    have hi := scanTimed_output_cost nums i 0 []
    simp only [outerTimed, List.length_append]
    omega

theorem current_work_covers_output : OutputCost run work := by
  intro nums
  have hsub : (run nums).length ≤
      (outerTimed nums (List.finRange nums.size)).1.length := by
    apply (implementation_correct nums).1.length_le_of_subset
    intro t ht
    simpa [run, outerTimed_value] using ht
  have hout := outerTimed_output_cost nums (List.finRange nums.size)
  unfold work runTimed
  simp only
  omega

theorem current_solver_correct : CorrectSolver run :=
  fun nums => (implementation_correct nums).2

theorem current_algorithm_quadratic_lower : QuadraticLower work :=
  every_correct_solver_quadratic_lower run work current_solver_correct current_work_covers_output

-- A bounded cost per primitive changes the constant, not the asymptotic class.
theorem upper_transfers_to_bounded_primitive_costs (T : Array Int → Nat) (B : Nat)
    (hT : ∀ nums, T nums ≤ B * work nums) : QuadraticUpper T := by
  obtain ⟨C, N, hC⟩ := current_algorithm_quadratic_upper
  refine ⟨B * C, N, ?_⟩
  intro nums hn
  have hu := Nat.mul_le_mul_left B (hC nums hn)
  exact Nat.le_trans (hT nums) (by simpa [Nat.mul_assoc] using hu)

-- The two requested conclusions, including a universal lower bound on OTHER
-- correct explicit-output algorithms, not merely on this particular program.
theorem current_algorithm_optimal :
    QuadraticUpper work ∧ QuadraticLower work ∧
      ∀ (solve : Array Int → List Triple) (T : Array Int → Nat),
        CorrectSolver solve → OutputCost solve T → ¬StrictlySubquadratic T := by
  exact ⟨current_algorithm_quadratic_upper, current_algorithm_quadratic_lower,
    no_subquadratic_correct_solver⟩

end ThreeSum.Complexity
