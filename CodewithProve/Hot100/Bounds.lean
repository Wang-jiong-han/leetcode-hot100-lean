import CodewithProve.Hot100.State
import CodewithProve.Hot100.Balance
import CodewithProve.ThreeSumDecisionLowerBound

/- All lower bounds quantify over competitors. Output costs assume an
   explicitly materialized new result, one cell per charged write. -/
namespace Hot100

open ThreeSum ThreeSum.Complexity in
theorem P15.lower (solve : Array Int → List Triple) (time : Array Int → Nat)
    (correct : CorrectSolver solve) (output : OutputCost solve time) :
    ¬StrictlySubquadratic time := ThreeSum.Complexity.no_subquadratic_correct_solver solve time correct output

theorem output_bound {xs ys : List α} {work : Nat} (h : ys.Perm xs)
    (writes : ys.length ≤ work) : xs.length ≤ work := h.length_eq ▸ writes

theorem P49.lower (ss : List (List Char)) {out : List (List (List Char))} {work : Nat}
    (ok : out.Perm ((P49.domain ss).map (P49.value ss)))
    (writes : out.length ≤ work) : (ss.map canon).eraseDups.length ≤ work := by
  simpa [P49.domain] using output_bound ok writes

theorem P283.lower (a : List Int) {out : List Int} {work : Nat}
    (ok : out.Perm ((P283.domain a).map (P283.value a)))
    (writes : out.length ≤ work) : a.length ≤ work := by
  simpa [P283.domain] using output_bound ok writes

theorem P239.lower (a : List Int) (k : Nat) {out : List Int} {work : Nat}
    (ok : out.Perm ((P239.domain a k).map (P239.value a k)))
    (writes : out.length ≤ work) : a.length + 1 - k ≤ work := by
  simpa [P239.domain] using output_bound ok writes

theorem P189.lower (a : List Int) (k : Nat) {out : List Int} {work : Nat}
    (ok : out.Perm ((P189.domain a k).map (P189.value a k)))
    (writes : out.length ≤ work) : a.length ≤ work := by
  simpa [P189.domain] using output_bound ok writes

theorem P238.lower (a : List Int) {out : List Int} {work : Nat}
    (ok : out.Perm ((P238.domain a).map (P238.value a)))
    (writes : out.length ≤ work) : a.length ≤ work := by
  simpa [P238.domain] using output_bound ok writes

theorem P73.lower (m : List (List Int)) {out : List (List Int)} {work : Nat}
    (ok : out.Perm ((P73.domain m).map (P73.value m)))
    (writes : out.length ≤ work) : m.length ≤ work := by
  simpa [P73.domain] using output_bound ok writes

theorem P48.lower (m : List (List Int)) {out : List (List Int)} {work : Nat}
    (ok : out.Perm ((P48.domain m).map (P48.value m)))
    (writes : out.length ≤ work) : m.length ≤ work := by
  simpa [P48.domain] using output_bound ok writes

theorem P739.lower (a : List Int) {out : List Nat} {work : Nat}
    (ok : out.Perm ((P739.domain a).map (P739.value a)))
    (writes : out.length ≤ work) : a.length ≤ work := by
  simpa [P739.domain] using output_bound ok writes

theorem P19.lower (a : List Int) (n : Nat) {out : List Int} {work : Nat}
    (ok : out.Perm ((P19.domain a n).map (P19.value a n)))
    (writes : out.length ≤ work) : a.length-1 ≤ work := by
  simpa [P19.domain] using output_bound ok writes

theorem P24.lower (a : List Int) {out : List Int} {work : Nat}
    (ok : out.Perm ((P24.domain a).map (P24.value a)))
    (writes : out.length ≤ work) : a.length ≤ work := by
  simpa [P24.domain] using output_bound ok writes

theorem P25.lower (a : List Int) (k : Nat) {out : List Int} {work : Nat}
    (ok : out.Perm ((P25.domain a k).map (P25.value a k)))
    (writes : out.length ≤ work) : a.length ≤ work := by
  simpa [P25.domain] using output_bound ok writes

theorem P138.lower (a : List (Int × Option Nat)) (base : Nat) {out : List (Int × Option Nat)} {work : Nat}
    (ok : out.Perm ((P138.domain a base).map (P138.value a base)))
    (writes : out.length ≤ work) : a.length ≤ work := by
  simpa [P138.domain] using output_bound ok writes

theorem P54.lower (m : List (List Int)) {out : List Int} {work : Nat}
    (ok : out.Perm ((P54.domain m).map (P54.value m)))
    (writes : out.length ≤ work) : m.flatten.length ≤ work := by
  simpa [P54.domain] using output_bound ok writes

theorem P78.lower (xs : List Int) {out : List (List Int)} {work : Nat}
    (ok : out.Perm (subsets xs)) (writes : out.length ≤ work) :
    2^xs.length ≤ work := by simpa using output_bound ok writes

theorem P206.lower (xs : List Int) {out : List Int} {work : Nat}
    (ok : out = xs.reverse) (writes : out.length ≤ work) : xs.length ≤ work := by
  simpa [ok] using writes

theorem P21.lower (a b : List Int) {out : List Int} {work : Nat}
    (ok : Ordered (a ++ b) out) (writes : out.length ≤ work) : (a ++ b).length ≤ work :=
  output_bound ok.1 writes

theorem P148.lower (a : List Int) {out : List Int} {work : Nat}
    (ok : Ordered a out) (writes : out.length ≤ work) : a.length ≤ work :=
  output_bound ok.1 writes

theorem P23.lower (a : List (List Int)) {out : List Int} {work : Nat}
    (ok : Ordered a.flatten out) (writes : out.length ≤ work) : a.flatten.length ≤ work :=
  output_bound ok.1 writes

theorem P75.lower (a : List Int) {out : List Int} {work : Nat}
    (ok : Ordered a out) (writes : out.length ≤ work) : a.length ≤ work :=
  output_bound ok.1 writes

theorem inorder_size (t : Tree) : (inorder t).length = size t := by
  induction t <;> simp_all [inorder,size] <;> omega

theorem P94.lower (t : Tree) {out : List Int} {work : Nat}
    (ok : out = inorder t) (writes : out.length ≤ work) : size t ≤ work := by
  simpa [ok,inorder_size] using writes

theorem P114.lower (t : Tree) {out : List Int} {work : Nat}
    (ok : out = preorder t) (writes : out.length ≤ work) : size t ≤ work := by
  simpa [ok,lengths,inorder_size] using writes

theorem P108.lower (a : List Int) {t : Tree} {work : Nat}
    (ok : inorder t = a) (writes : size t ≤ work) : a.length ≤ work := by
  simpa [← ok,inorder_size] using writes

theorem P105.lower (a : List Int) {t : Tree} {work : Nat}
    (ok : inorder t = a) (writes : size t ≤ work) : a.length ≤ work :=
  P108.lower a ok writes

theorem row_size (i : Nat) : (pascalRow i).length = i+1 := by
  induction i <;> simp_all [pascalRow]

theorem triangle_size (n : Nat) :
    2 * ((List.range n).map pascalRow).flatten.length = n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append,List.flatten_append, List.length_append, Nat.mul_add,ih]
    simp only [List.map_singleton,List.flatten_singleton,row_size]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

theorem P118.lower (n : Nat) {out : List (List Nat)} {work : Nat}
    (ok : out = (List.range n).map pascalRow) (writes : out.flatten.length ≤ work) :
    n*(n+1) ≤ 2*work := by
  rw [← triangle_size, ← ok]
  exact Nat.mul_le_mul_left 2 writes

-- Distinguishing inputs with yes/no comparisons. A depth-q tree can
-- distinguish at most 2^q different required answers.
inductive Binary (α β : Type) : Nat → Type where
  | done {q} (v : β) : Binary α β q
  | ask {q} (predicate : α → Bool) (l r : Binary α β q) : Binary α β (q+1)

namespace Binary
def eval {q : Nat} : Binary α β q → α → β
  | .done v, _ => v
  | .ask p l r, x => if p x then eval l x else eval r x

def leaves {q : Nat} : Binary α β q → List β
  | .done v => [v]
  | .ask _ l r => leaves l ++ leaves r

theorem reachable {q : Nat} (t : Binary α β q) (a : α) : eval t a ∈ leaves t := by
  induction t with
  | done => simp [eval,leaves]
  | ask p l r il ir => cases hp : p a <;> simp [eval,leaves,hp,il,ir]

theorem capacity {q : Nat} (t : Binary α β q) : (leaves t).length ≤ 2^q := by
  induction t with
  | done => simp only [leaves,List.length_singleton]; exact Nat.two_pow_pos _
  | ask p l r il ir =>
    rw [leaves,List.length_append,Nat.pow_succ]
    omega

theorem distinguish {q : Nat} (t : Binary α Nat q) (k : Nat)
    (h : ∀ i < k, ∃ x, eval t x = i) : k ≤ 2^q := by
  have hs : List.range k ⊆ leaves t := by
    intro i hi
    obtain ⟨x,hx⟩ := h i (List.mem_range.mp hi)
    exact hx ▸ reachable t x
  simpa using Nat.le_trans (List.nodup_range.length_le_of_subset hs) (capacity t)
end Binary

-- Sorted array [0,2,...,2(n-1)] and target 2i have insertion rank i,
-- also when i=n. The corollary assumes correctness on this family only.
theorem P35.lower {n q : Nat} (t : Binary Nat Nat q)
    (h : ∀ i ≤ n, t.eval (2*i) = i) : n+1 ≤ 2^q :=
  t.distinguish _ fun i hi => ⟨2*i,h i (by omega)⟩

theorem P33.lower {n q : Nat} (t : Binary Nat Nat q)
    (h : ∀ i < n, t.eval i = i) : n ≤ 2^q :=
  t.distinguish _ fun i hi => ⟨i,h i hi⟩

theorem P34.lower {n q : Nat} (t : Binary Nat Nat q)
    (h : ∀ i < n, t.eval i = i) : n ≤ 2^q :=
  t.distinguish _ fun i hi => ⟨i,h i hi⟩

-- Adaptive cell probes; the entire integer is revealed, local computation
-- is free. Boolean postprocessing of a numerical answer costs no probes.
namespace Probe
open ThreeSum.DecisionLowerBound
abbrev Machine := ThreeSum.DecisionLowerBound.Tree
def base (n : Nat) : Fin n → Int := fun _ => 0
def spike {n : Nat} (p : Fin n) : Fin n → Int := fun i => if i = p then 1 else 0

theorem sensitive {n q : Nat} (t : Machine n q)
    (h0 : evaluate t (base n) = false) (h1 : ∀ p, evaluate t (spike p) = true) :
    n ≤ q := by
  have hs : List.finRange n ⊆ trace t (base n) := by
    intro p _
    apply Classical.byContradiction
    intro hp
    have eq := evaluate_agrees t (base n) (spike p) (by
      intro i hi
      have hne : i ≠ p := by intro e; exact hp (e ▸ hi)
      simp [base,spike,hne])
    rw [h0,h1] at eq
    contradiction
  simpa using Nat.le_trans ((List.nodup_finRange n).length_le_of_subset hs) (trace_length t (base n))

theorem or_bound {n q : Nat} (t : Machine n q)
    (ok : ∀ x, evaluate t x = true ↔ ∃ i, x i > 0) : n ≤ q := by
  apply sensitive t
  · cases h : evaluate t (base n) with
    | false => rfl
    | true => have := (ok _).mp h; simp [base] at this
  · intro p
    exact (ok _).mpr ⟨p,by simp [spike]⟩
end Probe

open ThreeSum.DecisionLowerBound

-- Missing positive > 1 iff a 1 occurs.
theorem P41.lower {n q : Nat} (t : Probe.Machine n q)
    (ok : ∀ x, evaluate t x = true ↔ (1 : Int) ∈ List.ofFn x) : n ≤ q := by
  apply Probe.sensitive t
  · cases h : evaluate t (Probe.base n) with
    | false => rfl
    | true => have := (ok _).mp h; simp [Probe.base] at this
  · intro p
    apply (ok _).mpr
    exact List.mem_ofFn.mpr ⟨p, by simp [Probe.spike]⟩

-- Maximum subarray sum > 0 iff some element > 0, via the singleton.
-- The same decision is obtained by asking if the largest element > 0.
theorem P215.lower {n q : Nat} (t : Probe.Machine n q)
    (ok : ∀ x, evaluate t x = true ↔ ∃ i, x i > 0) : n ≤ q := Probe.or_bound t ok

theorem P53.lower {n q : Nat} (t : Probe.Machine n q)
    (ok : ∀ x, evaluate t x = true ↔ ∃ l b r : List Int,
      List.ofFn x = l ++ b ++ r ∧ b.sum > 0) : n ≤ q := by
  apply Probe.or_bound t
  intro x
  rw [ok]
  constructor
  · rintro ⟨l,b,r,e,h⟩
    have pos : ∃ v ∈ b, v > 0 := by
      clear e
      induction b with
      | nil => simp at h
      | cons v vs ih =>
        simp only [List.sum_cons] at h
        by_cases hv : v > 0
        · exact ⟨v, by simp,hv⟩
        · obtain ⟨w,hw,hp⟩ := ih (by omega)
          exact ⟨w,by simp [hw],hp⟩
    obtain ⟨v,hv,hp⟩ := pos
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (show v ∈ List.ofFn x by simp [e,hv])
    exact ⟨i,hp⟩
  · rintro ⟨i,hi⟩
    obtain ⟨l,r,e⟩ := List.append_of_mem (List.mem_ofFn.mpr ⟨i,rfl⟩ : x i ∈ List.ofFn x)
    exact ⟨l,[x i],r,by simpa using e,by simpa using hi⟩

end Hot100
