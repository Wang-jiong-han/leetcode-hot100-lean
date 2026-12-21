import CodewithProve.Hot100.Traversals
namespace Hot100
open Tree

def mass (xs : List Tree) := (xs.map size).sum
def labels : List Tree → List Int
  | [] => []
  | nil::xs => labels xs
  | node v _ _ :: xs => v::labels xs

def children : List Tree → List Tree
  | [] => []
  | nil::xs => children xs
  | node _ l r :: xs => l::r::children xs

def rows : List Tree → List (List Int)
  | [] => []
  | t::ts => combineLevels (levels t) (rows ts)

theorem merge_empty (a : List (List Int)) : combineLevels a [] = a := by cases a <;> rfl
theorem merge_assoc (a b c : List (List Int)) :
    combineLevels (combineLevels a b) c = combineLevels a (combineLevels b c) := by
  induction a generalizing b c with
  | nil => rfl
  | cons x xs ih => cases b <;> cases c <;> simp [combineLevels,merge_empty,ih]

theorem rows_step (xs : List Tree) :
    (labels xs = [] ∧ rows xs = [] ∧ children xs = []) ∨
    (labels xs ≠ [] ∧ rows xs = labels xs :: rows (children xs)) := by
  induction xs with
  | nil => exact .inl ⟨rfl,rfl,rfl⟩
  | cons t xs ih =>
    cases t with
    | nil => exact ih
    | node v l r =>
      right
      rcases ih with ⟨e,h,g⟩|⟨_,h⟩
      · simp [labels,children,rows,h,e,g,levels,merge_empty]
      · simp [labels,children,rows,h,levels,combineLevels,merge_assoc]

theorem mass_split (xs : List Tree) :
    mass xs = (labels xs).length + mass (children xs) ∧
    (children xs).length = 2*(labels xs).length := by
  induction xs with
  | nil => simp [mass,labels,children]
  | cons t xs ih =>
    cases t <;> simp [mass,size,labels,children] at * <;> omega

-- Nil placeholders are inspected once. Charge for both passes over a
-- frontier, including writing a value and allocating two child slots.
def bfs (xs : List Tree) : List (List Int) × Nat :=
  let row := labels xs
  if row = [] then ([],4*xs.length+3) else
    let z := bfs (children xs)
    (row::z.1,z.2+12*xs.length+4)
termination_by mass xs
decreasing_by
  have := (mass_split xs).1
  have := List.length_pos_iff.mpr (show labels xs ≠ [] by assumption)
  omega

theorem bfs_ok (xs : List Tree) : (bfs xs).1 = rows xs ∧
    (bfs xs).2 ≤ 28*mass xs + 12*xs.length + 3 := by
  rw [bfs]
  obtain ⟨m,c⟩ := mass_split xs
  rcases rows_step xs with ⟨e,h,_⟩|⟨e,h⟩
  · simp [e,h]; omega
  · obtain ⟨a,b⟩ := bfs_ok (children xs)
    have := List.length_pos_iff.mpr e
    simp [e,h,a]; omega
termination_by mass xs
decreasing_by have := List.length_pos_iff.mpr e; omega

theorem row_cells (xs : List Tree) : (rows xs).flatten.length = mass xs := by
  obtain ⟨m,c⟩ := mass_split xs
  rcases rows_step xs with ⟨e,h,g⟩|⟨e,h⟩
  · rw [m,e,g,h]; simp [mass]
  · rw [h,List.flatten_cons,List.length_append,row_cells (children xs)]
    exact m.symm
termination_by mass xs
decreasing_by have := List.length_pos_iff.mpr e; omega

def P102.fast (t : Tree) := bfs [t]
theorem P102.verified (t : Tree) : (P102.fast t).1 = levels t ∧
    (P102.fast t).2 ≤ 28*size t+15 := by
  simpa [P102.fast,rows,mass,merge_empty,Nat.add_assoc] using bfs_ok [t]

def rightmost : List (List Int) → List Int × Nat
  | [] => ([],1)
  | row::xs =>
    let r := rightmost xs
    (match row.getLast? with | none => r.1 | some v => v::r.1, r.2+4*row.length+4)

theorem right_ok (xs : List (List Int)) :
    (rightmost xs).1 = xs.filterMap List.getLast? ∧
    (rightmost xs).2 = 4*xs.flatten.length+4*xs.length+1 := by
  induction xs with
  | nil => simp [rightmost]
  | cons row xs ih =>
    rw [rightmost]
    cases e : row.getLast? <;>
      simp [e,ih.1,ih.2] <;> omega

theorem rows_bound (xs : List Tree) : (rows xs).length ≤ mass xs := by
  obtain ⟨m,c⟩ := mass_split xs
  rcases rows_step xs with ⟨_,h,_⟩|⟨e,h⟩
  · simp [h]
  · have := rows_bound (children xs)
    have := List.length_pos_iff.mpr e
    rw [h,List.length_cons]; omega
termination_by mass xs
decreasing_by have := List.length_pos_iff.mpr e; omega

def P199.fast (t : Tree) :=
  let a := bfs [t]
  let b := rightmost a.1
  (b.1,a.2+b.2+2)

theorem P199.verified (t : Tree) : (P199.fast t).1 = (levels t).filterMap List.getLast? ∧
    (P199.fast t).2 ≤ 36*size t+18 := by
  obtain ⟨h,b⟩ := bfs_ok [t]
  obtain ⟨eq,c⟩ := right_ok (rows [t])
  have a := row_cells [t]
  have l := rows_bound [t]
  simp only [P199.fast,h,eq,c,a]
  simp [mass,rows,merge_empty] at *
  omega

#guard (P102.fast sample).1 == [[2],[1,3]]
#guard (P199.fast sample).1 == [2,3]
end Hot100
