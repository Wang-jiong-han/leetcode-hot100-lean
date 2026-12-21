import CodewithProve.Hot100.Families
namespace Hot100

-- A binary comparison with a constant pivot, on a fixed sorted row.
-- Equality can be simulated by two ordered comparisons.
inductive Cuts : Nat → Type where
  | stop {q : Nat} (b : Bool) : Cuts q
  | ask {q : Nat} (p : Nat) (l r : Cuts q) : Cuts (q+1)

namespace Cuts
def eval {q} : Cuts q → Nat → Bool
  | .stop b,_ => b
  | .ask p l r,x => if x ≤ p then eval l x else eval r x

def label {q} : Cuts q → Nat → Nat
  | .stop _,_ => 0
  | @ask q p l r,x => if x ≤ p then label l x else 2^q + label r x

theorem bound (t : Cuts q) (x : Nat) : t.label x < 2^q := by
  induction t with
  | stop => exact Nat.two_pow_pos _
  | ask p l r hl hr =>
    rw [label,Nat.pow_succ]; split <;> omega

theorem convex (t : Cuts q) {x y z : Nat} (a : x ≤ z) (b : z ≤ y)
    (e : t.label x = t.label y) : t.eval x = t.eval z := by
  induction t with
  | stop => rfl
  | ask p l r hl hr =>
    have := bound l x
    by_cases h : y ≤ p
    · have hx : x ≤ p := by omega
      have hz : z ≤ p := by omega
      simp [label,h,hx] at e
      simpa [eval,hx,hz] using hl e
    · have hx : ¬ x ≤ p := by
        intro hx
        simp [label,h,hx] at e
        omega
      have hz : ¬ z ≤ p := by omega
      simp [label,h,hx] at e
      simpa [eval,hx,hz] using hr e
end Cuts

-- A sorted matrix with row-major contents 0,2,...,2(N-1).
theorem P74.lower {n q : Nat} (t : Cuts q)
    (ok : ∀ x, t.eval x = true ↔ ∃ i < n, x = 2*i) : n ≤ 2^q := by
  have sep (i j : Nat) (hi : i < n) (h : i < j) :
      t.label (2*i) ≠ t.label (2*j) := by
    intro e
    have hx := (ok _).mpr ⟨i,hi,rfl⟩
    rw [t.convex (z := 2*i+1) (by omega) (by omega) e] at hx
    obtain ⟨k,_,eq⟩ := (ok _).mp hx
    omega
  let f := fun i => t.label (2*i)
  have nd : ((List.range n).map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.nodup_range.imp_of_mem
    intro i j hi hj ne he
    by_cases h : i < j
    · exact sep i j (List.mem_range.mp hi) h he
    · exact sep j i (List.mem_range.mp hj) (by omega) he.symm
  have sub : (List.range n).map f ⊆ List.range (2^q) := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact List.mem_range.mpr (t.bound _)
  simpa using nd.length_le_of_subset sub

-- Distinct rotated keys. The leaf chooses an input index, not a constant
-- minimum value. The model allows any one-bit predicate for branching.
def rotatedKey (n i j : Nat) := if j < i then n-i+j else j-i

theorem P153.lower {n q : Nat} (t : Binary Nat Nat q)
    (ok : ∀ i < n, t.eval i < n ∧ ∀ j < n, rotatedKey n i (t.eval i) ≤ rotatedKey n i j) :
    n ≤ 2^q := by
  apply t.distinguish
  intro i hi
  refine ⟨i,?_⟩
  have h := (ok i hi).2 i hi
  unfold rotatedKey at h
  split at h <;> simp at h <;> omega

-- For 2n-1 keys the median is the nth. A=[0,...,n-1],
-- B consists of n-1-i copies of -1 followed by i copies of n.
-- No B position can be returned by a correct selector.
def medianFamily (n i : Nat) : List Int :=
  List.replicate (n-1-i) (-1) ++ (List.range n).map Int.ofNat ++ List.replicate i (Int.ofNat n)

theorem P4.lower {n q : Nat} (t : Binary Nat Nat q)
    (ok : ∀ i < n, (medianFamily n i)[n-1]? = some (Int.ofNat (t.eval i))) : n ≤ 2^q := by
  apply t.distinguish
  intro i hi
  refine ⟨i,?_⟩
  have h := ok i hi
  unfold medianFamily at h
  rw [List.getElem?_append_left (by simp;omega),
      List.getElem?_append_right (by simp),List.length_replicate,
      show n-1-(n-1-i) = i by omega,List.getElem?_map,List.getElem?_range hi] at h
  simp at h
  omega
end Hot100
