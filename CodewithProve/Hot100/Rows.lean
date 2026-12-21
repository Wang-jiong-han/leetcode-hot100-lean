import CodewithProve.Hot100.Construct
namespace Hot100

open ThreeSum ThreeSum.Complexity in
theorem P15.verified : CorrectSolver ThreeSum.run ∧ QuadraticUpper work ∧ QuadraticLower work :=
  ⟨current_solver_correct,current_algorithm_quadratic_upper,current_algorithm_quadratic_lower⟩

namespace P78
-- The generator shares tails. A separate final traversal copies every
-- element into fresh lists. Its cost includes every output cell.
def grow : List Int → List (List Int) × Nat
  | [] => ([[]],3)
  | x::xs =>
    let r := grow xs
    (r.1 ++ r.1.map (x::·),r.2+12*r.1.length+4)
theorem grow_ok (a : List Int) :
    (grow a).1 = subsets a ∧ (grow a).2 + 9 = 12*2^a.length+4*a.length := by
  induction a with
  | nil => simp [grow,subsets]
  | cons x xs ih =>
    simp only [grow,ih.1,subsets,length_subsets,List.length_cons,Nat.pow_succ]
    exact ⟨trivial,by omega⟩
def copyAll : List (List Int) → List (List Int) × Nat
  | [] => ([],2)
  | x::xs =>
    let r := copyAll xs
    (x.map id :: r.1,r.2+6*x.length+4)
theorem copy_ok (a : List (List Int)) :
    copyAll a = (a,6*a.flatten.length+4*a.length+2) := by
  induction a <;> simp_all [copyAll] <;> omega
def fast (a : List Int) :=
  let r := grow a
  let v := copyAll r.1
  (v.1,r.2+v.2)
theorem verified (a : List Int) (h : a.Nodup) :
    (fast a).1.Nodup ∧ (∀ b, b ∈ (fast a).1 ↔ b.Sublist a) ∧
    (fast a).2 + 7 = 3*(a.length*2^a.length) + 16*2^a.length + 4*a.length := by
  obtain ⟨e,w⟩ := grow_ok a
  simp only [fast,e,copy_ok,length_subsets]
  exact ⟨subsets_nodup a h,mem_subsets a,by have := subset_cells a;omega⟩
#guard (fast [1,2,3]).1.length == 8
end P78

namespace P118
-- Keep a running row instead of recomputing each row from scratch.
def rows : Nat → List (List Nat) × List Nat × Nat
  | 0 => ([],[1],3)
  | n+1 =>
    let r := rows n
    let prev := r.2.1
    (prev::r.1,List.zipWith (· + ·) (0::prev) (prev++[0]),r.2.2+12*prev.length+8)
theorem maintained (n : Nat) :
    rows n = (((List.range n).map pascalRow).reverse,pascalRow n,6*(n*(n+1))+8*n+3) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rows,ih,List.range_succ,List.map_append,List.reverse_append,pascalRow]
    simp only [row_size,List.map_cons,List.map_nil,List.reverse_singleton,List.singleton_append]
    congr 2
    rw [Nat.add_mul n 1,Nat.mul_add n (n+1),Nat.mul_one,Nat.one_mul]
    omega
def fast (n : Nat) :=
  let r := rows n
  (r.1.reverse,r.2.2+5*r.1.length+2)
theorem verified (n : Nat) :
    (fast n).1 = (List.range n).map pascalRow ∧
    (fast n).2 = 6*(n*(n+1))+13*n+5 := by
  simp [fast,maintained];omega
#guard (fast 4).1 == [[1],[1,1],[1,2,1],[1,3,3,1]]
end P118
end Hot100
