import CodewithProve.Hot100.Core

namespace Hot100

inductive Tree where
  | nil
  | node (v : Int) (l r : Tree)
  deriving Repr, BEq, DecidableEq, Inhabited

open Tree

def size : Tree → Nat
  | nil => 0
  | node _ l r => size l + size r + 1

def walk (z : α) (f : Int → α → α → α) : Tree → α × Nat
  | nil => (z,0)
  | node v l r =>
    let a := walk z f l
    let b := walk z f r
    (f v a.1 b.1, a.2 + b.2 + 1)

theorem visits (z : α) (f : Int → α → α → α) (t : Tree) :
    (walk z f t).2 = size t := by
  induction t <;> simp_all [walk,size]

def inorder : Tree → List Int
  | nil => []
  | node v l r => inorder l ++ [v] ++ inorder r

def preorder : Tree → List Int
  | nil => []
  | node v l r => v :: (preorder l ++ preorder r)

def height : Tree → Nat
  | nil => 0
  | node _ l r => max (height l) (height r) + 1

def mirror : Tree → Tree
  | nil => nil
  | node v l r => node v (mirror r) (mirror l)

def diameter : Tree → Nat
  | nil => 0
  | node _ l r => max (height l + height r) (max (diameter l) (diameter r))

def combineLevels : List (List Int) → List (List Int) → List (List Int)
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a++b)::combineLevels as bs

def levels : Tree → List (List Int)
  | nil => []
  | node v l r => [v] :: combineLevels (levels l) (levels r)

def sample := node 2 (node 1 nil nil) (node 3 nil nil)

namespace P94
def run := walk ([] : List Int) (fun v l r => l ++ [v] ++ r)
theorem correct (t : Tree) : (run t).1 = inorder t := by
  unfold run
  induction t <;> simp_all [walk,inorder]
theorem cost (t : Tree) : (run t).2 = size t := visits .. 
#guard (run sample).1 == [1,2,3]
end P94

namespace P104
def run := walk (0 : Nat) (fun _ l r => max l r + 1)
theorem correct (t : Tree) : (run t).1 = height t := by
  unfold run
  induction t <;> simp_all [walk,height]
theorem cost (t : Tree) : (run t).2 = size t := visits .. 
#guard (run sample).1 == 2
end P104

namespace P226
def run := walk nil (fun v l r => node v r l)
theorem correct (t : Tree) : (run t).1 = mirror t := by
  unfold run
  induction t <;> simp_all [walk,mirror]
theorem cost (t : Tree) : (run t).2 = size t := visits .. 
#guard (run sample).1 == node 2 (node 3 nil nil) (node 1 nil nil)
end P226

namespace P543
def run := walk ((0,0) : Nat × Nat) (fun _ l r => (max l.1 r.1 + 1, max (l.1+r.1) (max l.2 r.2)))
theorem correct (t : Tree) : (run t).1 = (height t, diameter t) := by
  unfold run
  induction t <;> simp_all [walk,height,diameter]
theorem cost (t : Tree) : (run t).2 = size t := visits .. 
#guard (run sample).1 == (2,2)
end P543

namespace P102
def run := walk ([] : List (List Int)) (fun v l r => [v] :: combineLevels l r)
theorem correct (t : Tree) : (run t).1 = levels t := by
  unfold run
  induction t <;> simp_all [walk,levels]
theorem cost (t : Tree) : (run t).2 = size t := visits .. 
#guard (run sample).1 == [[2],[1,3]]
end P102

namespace P114
def run := walk ([] : List Int) (fun v l r => v :: (l ++ r))
theorem correct (t : Tree) : (run t).1 = preorder t := by
  unfold run
  induction t <;> simp_all [walk,preorder]
theorem cost (t : Tree) : (run t).2 = size t := visits .. 
#guard (run sample).1 == [2,1,3]
end P114

namespace P101
def run (t : Tree) := (decide ((P226.run t).1 = t), (P226.run t).2)
theorem correct (t : Tree) : (run t).1 = true ↔ mirror t = t := by
  simp [run, P226.correct]
theorem cost (t : Tree) : (run t).2 = size t := P226.cost _
#guard !(run sample).1
end P101

namespace P98
def run (t : Tree) := (decide ((P94.run t).1.Pairwise (· < ·)), (P94.run t).2)
theorem correct (t : Tree) : (run t).1 = true ↔ (inorder t).Pairwise (· < ·) := by
  simp [run, P94.correct]
theorem cost (t : Tree) : (run t).2 = size t := P94.cost _
#guard (run sample).1
end P98

namespace P230
def run (t : Tree) (k : Nat) := ((P94.run t).1[k-1]?, (P94.run t).2)
theorem correct (t : Tree) (k : Nat) : (run t k).1 = (inorder t)[k-1]? := by
  simp [run, P94.correct]
theorem cost (t : Tree) (k : Nat) : (run t k).2 = size t := P94.cost _
#guard (run sample 2).1 == some 2
end P230

namespace P199
def run (t : Tree) := ((P102.run t).1.filterMap List.getLast?, (P102.run t).2)
theorem correct (t : Tree) : (run t).1 = (levels t).filterMap List.getLast? := by
  simp [run, P102.correct]
theorem cost (t : Tree) : (run t).2 = size t := P102.cost _
#guard (run sample).1 == [2,3]
end P199

-- All downward, nonempty path sums that begin at the root.
def down : Tree → List Int
  | nil => []
  | node v l r => v :: (down l ++ down r).map (v + ·)

def downward : Tree → List Int
  | nil => []
  | node v l r => down (node v l r) ++ downward l ++ downward r

namespace P437
def visit (v : Int) (l r : List Int × List Int) :=
  let d := v :: (l.1 ++ r.1).map (v + ·)
  (d, d ++ l.2 ++ r.2)
theorem paths (t : Tree) :
    (walk ([],[]) visit t).1 = (down t, downward t) := by
  induction t <;> simp_all [walk, visit, downward, down]
def run (t : Tree) (target : Int) :=
  let w := walk ([],[]) visit t
  (w.1.2.count target,w.2)
theorem correct (t : Tree) (target : Int) :
    (run t target).1 = (downward t).count target := by simp [run, paths]
theorem cost (t : Tree) (target : Int) : (run t target).2 = size t := visits ([],[]) visit t
#guard (run sample 3).1 == 2
end P437

-- Every undirected simple path has a unique topmost node.
def through (v : Int) (l r : List Int) :=
  (0::l).flatMap fun a => (0::r).map fun b => a + v + b

def allPaths : Tree → List Int
  | nil => []
  | node v l r => through v (down l) (down r) ++ allPaths l ++ allPaths r

namespace P124
def visit (v : Int) (l r : List Int × List Int) :=
  (v :: (l.1 ++ r.1).map (v + ·), through v l.1 r.1 ++ l.2 ++ r.2)
theorem paths (t : Tree) :
    (walk ([],[]) visit t).1 = (down t, allPaths t) := by
  induction t <;> simp_all [walk, visit, allPaths, down]
def run (t : Tree) :=
  let w := walk ([],[]) visit t
  (w.1.2.max?,w.2)
theorem correct (t : Tree) : (run t).1 = (allPaths t).max? := by simp [run, paths]
theorem cost (t : Tree) : (run t).2 = size t := visits ([],[]) visit t
#guard (run sample).1 == some 6
#guard (run (node (-5) nil nil)).1 == some (-5)
end P124

namespace P236
def solve (a b : Int) : Tree → Option Int
  | nil => none
  | node v l r =>
    if v == a || v == b then some v else
    match solve a b l, solve a b r with
    | none, y => y
    | x, none => x
    | some _, some _ => some v

def run (t : Tree) (a b : Int) := walk (none : Option Int) (fun v l r =>
  if v == a || v == b || (l.isSome && r.isSome) then some v else l.or r) t
theorem correct (t : Tree) (a b : Int) : (run t a b).1 = solve a b t := by
  unfold run
  induction t with
  | nil => rfl
  | node v l r il ir =>
    simp only [walk, il, ir, solve]
    cases solve a b l <;> cases solve a b r <;> simp [Option.or] <;> grind
theorem cost (t : Tree) (a b : Int) : (run t a b).2 = size t := visits ..
#guard (run sample 1 3).1 == some 2
end P236

-- Split a nonempty inorder list at a pivot. Extra input is preorder
-- for reconstruction, and unused for the median-split construction.
def build (pivot : List Int → List Int → Nat) (pre xs : List Int) : Tree × Nat :=
  match xs with
  | [] => (nil,0)
  | x::t =>
    let i := min (pivot pre (x::t)) t.length
    let l := build pivot pre.tail ((x::t).take i)
    let r := build pivot (pre.drop (i+1)) ((x::t).drop (i+1))
    (node ((x::t).getD i 0) l.1 r.1, l.2+r.2+1)
termination_by xs.length
decreasing_by all_goals simp only [List.length_take,List.length_drop,List.length_cons]; omega

theorem built (f : List Int → List Int → Nat) (pre xs : List Int) :
    inorder (build f pre xs).1 = xs ∧ (build f pre xs).2 = xs.length := by
  rw [build.eq_def]
  cases xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x t =>
    let i := min (f pre (x::t)) t.length
    have hi : i < (x::t).length := by simp [i]; omega
    have hl := built f pre.tail ((x::t).take i)
    have hr := built f (pre.drop (i+1)) ((x::t).drop (i+1))
    change inorder (node _ (build f pre.tail ((x::t).take i)).1
      (build f (pre.drop (i+1)) ((x::t).drop (i+1))).1) = _ ∧
      (build f pre.tail ((x::t).take i)).2 + (build f (pre.drop (i+1)) ((x::t).drop (i+1))).2 + 1 = _
    rw [inorder,hl.1,hr.1,hl.2,hr.2,List.length_take,List.length_drop]
    constructor
    · rw [List.append_assoc, List.singleton_append]
      change (x::t).take i ++ (x::t).getD i 0 :: (x::t).drop (i+1) = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        ← List.drop_eq_getElem_cons hi, List.take_append_drop]
    · omega
termination_by xs.length
decreasing_by all_goals simp only [List.length_take,List.length_drop]; omega

namespace P108
def run (a : List Int) := build (fun _ xs => xs.length / 2) [] a
theorem correct (a : List Int) : inorder (run a).1 = a := (built ..).1
theorem cost (a : List Int) : (run a).2 = a.length := (built ..).2
#guard (run [1,2,3]).1 == sample
end P108

namespace P105
def pivot (p a : List Int) := a.idxOf (p.headD 0)
def run := build pivot
theorem correct (p a : List Int) : inorder (run p a).1 = a := (built ..).1
theorem cost (p a : List Int) : (run p a).2 = a.length := (built ..).2
#guard (run [2,1,3] [1,2,3]).1 == sample
end P105
end Hot100
