import CodewithProve.ThreeSum

namespace ThreeSum.Complexity

-- 3m negative values, 2m positive values, then optional zero padding.
-- Choose b in [1,m], c in [m+1,2m]: there are exactly m*m such pairs.
def hardInput (m padding : Nat) : Array Int :=
  Array.ofFn fun i : Fin (5 * m + padding) =>
    if i.val < 3 * m then -((i.val : Int) + 1)
    else if i.val < 5 * m then ((i.val - 3 * m : Nat) : Int) + 1
    else 0

@[simp] theorem hardInput_size (m padding : Nat) :
    (hardInput m padding).size = 5 * m + padding := by
  simp [hardInput]

def witness (m x y : Nat) : Triple :=
  (-((m : Int) + x + y + 2), (x : Int) + 1, (m : Int) + y + 1)

theorem witness_valid (m padding x y : Nat) (hx : x < m) (hy : y < m) :
    Valid (hardInput m padding) (witness m x y) := by
  let i : Fin (hardInput m padding).size :=
    ⟨m + x + y + 1, by rw [hardInput_size]; omega⟩
  let j : Fin (hardInput m padding).size :=
    ⟨3 * m + x, by rw [hardInput_size]; omega⟩
  let k : Fin (hardInput m padding).size :=
    ⟨4 * m + y, by rw [hardInput_size]; omega⟩
  have ha : m + x + y + 1 < 3 * m := by omega
  have hb : ¬3 * m + x < 3 * m := by omega
  have hb' : 3 * m + x < 5 * m := by omega
  have hc : ¬4 * m + y < 3 * m := by omega
  have hc' : 4 * m + y < 5 * m := by omega
  have hi : (hardInput m padding)[i] = -((m : Int) + x + y + 2) := by
    simp [hardInput, i, ha] <;> omega
  have hj : (hardInput m padding)[j] = (x : Int) + 1 := by
    simp [hardInput, j, hb, hb']
  have hk : (hardInput m padding)[k] = (m : Int) + y + 1 := by
    simp [hardInput, k, hc, hc']
    omega
  have hij : i ≠ j := by intro he; have := congrArg Fin.val he; dsimp [i, j] at this; omega
  have hik : i ≠ k := by intro he; have := congrArg Fin.val he; dsimp [i, k] at this; omega
  have hjk : j ≠ k := by intro he; have := congrArg Fin.val he; dsimp [j, k] at this; omega
  unfold Valid witness
  dsimp only
  exact ⟨by omega, by omega, by omega, i, j, k, hij, hik, hjk, hi, hj, hk⟩

def gridTriple (m : Nat) (q : Fin (m * m)) : Triple :=
  witness m (q.val / m) (q.val % m)

theorem gridTriple_injective (m : Nat) (a b : Fin (m * m))
    (he : gridTriple m a = gridTriple m b) : a = b := by
  have hx := congrArg (fun t : Triple => t.2.1) he
  have hy := congrArg (fun t : Triple => t.2.2) he
  dsimp [gridTriple, witness] at hx hy
  have hx' : a.val / m = b.val / m := by omega
  have hy' : a.val % m = b.val % m := by omega
  have ha := Nat.div_add_mod a.val m
  have hb := Nat.div_add_mod b.val m
  apply Fin.ext
  rw [hx', hy'] at ha
  omega

def witnesses (m : Nat) : List Triple :=
  (List.finRange (m * m)).map (gridTriple m)

theorem witnesses_nodup (m : Nat) : (witnesses m).Nodup := by
  apply List.Pairwise.map (gridTriple m) ?_ (List.nodup_finRange (m * m))
  intro a b hne he
  exact hne (gridTriple_injective m a b he)

@[simp] theorem witnesses_length (m : Nat) : (witnesses m).length = m * m := by
  simp [witnesses]

theorem witnesses_valid (m padding : Nat) (hm : 0 < m) (t : Triple)
    (ht : t ∈ witnesses m) : Valid (hardInput m padding) t := by
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp ht
  apply witness_valid
  · exact (Nat.div_lt_iff_lt_mul hm).mpr q.isLt
  · exact Nat.mod_lt q.val hm

def CorrectSolver (solve : Array Int → List Triple) : Prop :=
  ∀ nums t, t ∈ solve nums ↔ Valid nums t

-- This is the explicit-output model assumption, not an axiom about hardware.
def OutputCost (solve : Array Int → List Triple) (time : Array Int → Nat) : Prop :=
  ∀ nums, (solve nums).length ≤ time nums

theorem hard_output_lower_bound (solve : Array Int → List Triple)
    (correct : CorrectSolver solve) (m padding : Nat) (hm : 0 < m) :
    m * m ≤ (solve (hardInput m padding)).length := by
  rw [← witnesses_length m]
  apply (witnesses_nodup m).length_le_of_subset
  intro t ht
  exact (correct _ _).mpr (witnesses_valid m padding hm t ht)

theorem hard_time_lower_bound (solve : Array Int → List Triple)
    (time : Array Int → Nat) (correct : CorrectSolver solve)
    (output : OutputCost solve time) (m padding : Nat) (hm : 0 < m) :
    m * m ≤ time (hardInput m padding) :=
  Nat.le_trans (hard_output_lower_bound solve correct m padding hm) (output _)

-- Worst-case Omega(n^2): at EVERY sufficiently large input size, some input
-- needs at least n^2 / C units. Integer scaling avoids real-analysis imports.
def QuadraticLower (T : Array Int → Nat) : Prop :=
  ∃ C N : Nat, 0 < C ∧ ∀ n, N ≤ n →
    ∃ nums : Array Int, nums.size = n ∧ n * n ≤ C * T nums

theorem every_correct_solver_quadratic_lower (solve : Array Int → List Triple)
    (time : Array Int → Nat) (correct : CorrectSolver solve)
    (output : OutputCost solve time) : QuadraticLower time := by
  refine ⟨100, 5, by omega, ?_⟩
  intro n hn
  let m := n / 5
  let padding := n % 5
  have hd : 5 * m + padding = n := Nat.div_add_mod n 5
  have hp : padding < 5 := Nat.mod_lt n (by omega)
  have hm : 0 < m := by omega
  have hl := hard_time_lower_bound solve time correct output m padding hm
  have hnle : n ≤ 10 * m := by omega
  have hsq := Nat.mul_le_mul hnle hnle
  have hsq' : n * n ≤ 100 * (m * m) := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hsq
  refine ⟨hardInput m padding, by simpa using hd, ?_⟩
  exact Nat.le_trans hsq' (Nat.mul_le_mul_left 100 hl)

-- Uniform little-o(n^2), stated with integer reciprocal constants.
def StrictlySubquadratic (T : Array Int → Nat) : Prop :=
  ∀ K : Nat, 0 < K → ∃ N : Nat,
    ∀ nums, N ≤ nums.size → K * T nums < nums.size * nums.size

theorem no_subquadratic_correct_solver (solve : Array Int → List Triple)
    (time : Array Int → Nat) (correct : CorrectSolver solve)
    (output : OutputCost solve time) : ¬StrictlySubquadratic time := by
  intro hfast
  obtain ⟨C, N, hC, hlower⟩ := every_correct_solver_quadratic_lower solve time correct output
  obtain ⟨M, hupper⟩ := hfast C hC
  obtain ⟨nums, hsize, hslow⟩ := hlower (N + M) (by omega)
  have hquick := hupper nums (by omega)
  rw [hsize] at hquick
  omega

end ThreeSum.Complexity
