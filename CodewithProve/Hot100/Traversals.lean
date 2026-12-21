import CodewithProve.Hot100.Rotations
namespace Hot100
open Tree

-- Pair the original constant-work postorder visitors with the costs of
-- empty-frame tests and nonempty frames. All three visitors inspect only
-- a bounded number of words, never traverse a result subtree.
def postCost (k : Nat) : Tree → Nat
  | nil => 2
  | node _ l r => postCost k l + postCost k r + k

theorem postTime (k : Nat) (t : Tree) : postCost k t = (k+2)*size t+2 := by
  induction t <;> simp_all [postCost,size,Nat.mul_add] <;> omega

theorem P104.verified (t : Tree) : (P104.run t).1 = height t ∧
    postCost 8 t = 10*size t+2 := ⟨P104.correct _,postTime 8 _⟩
theorem P226.verified (t : Tree) : (P226.run t).1 = mirror t ∧
    mirror (P226.run t).1 = t ∧ postCost 8 t = 10*size t+2 :=
  ⟨P226.correct _,by rw [P226.correct,mirror_twice],postTime 8 _⟩
theorem P543.verified (t : Tree) : P543.answer t = diameter t ∧
    postCost 14 t = 16*size t+2 :=
  ⟨by simp [P543.answer,P543.correct],postTime 14 _⟩

-- Pass the already constructed suffix, so no traversal uses list append.
def inorderAcc : Tree → List Int → List Int × Nat
  | nil,acc => (acc,2)
  | node v l r,acc =>
    let a := inorderAcc r acc
    let b := inorderAcc l (v::a.1)
    (b.1,a.2+b.2+7)

theorem inorder_ok (t : Tree) (acc : List Int) :
    inorderAcc t acc = (inorder t ++ acc,9*size t+2) := by
  induction t generalizing acc <;> simp_all [inorderAcc,inorder,size,Nat.mul_add] <;> omega

def P94.fast (t : Tree) := inorderAcc t []
theorem P94.verified (t : Tree) : P94.fast t = (inorder t,9*size t+2) := by
  simp [P94.fast,inorder_ok]

-- Build a right spine. The specification checks both preorder and shape.
def flattenAcc : Tree → Tree → Tree × Nat
  | nil,acc => (acc,2)
  | node v l r,acc =>
    let a := flattenAcc r acc
    let b := flattenAcc l a.1
    (node v nil b.1,a.2+b.2+8)

def rightList : List Int → Tree
  | [] => nil
  | x::xs => node x nil (rightList xs)

theorem flat_ok (t : Tree) (acc : List Int) :
    flattenAcc t (rightList acc) = (rightList (preorder t ++ acc),10*size t+2) := by
  induction t generalizing acc <;> simp_all [flattenAcc,preorder,size,rightList,Nat.mul_add] <;> omega

def P114.fast (t : Tree) := flattenAcc t nil
theorem P114.verified (t : Tree) : P114.fast t = (rightList (preorder t),10*size t+2) := by
  simpa [P114.fast,rightList] using flat_ok t []

-- Validate strictly increasing order using adjacent comparisons only.
def orderedFrom (v : Int) : List Int → Bool × Nat
  | [] => (true,2)
  | x::xs =>
    if v < x then
      let r := orderedFrom x xs
      (r.1,r.2+4)
    else (false,4)

theorem ordered_ok (v : Int) (l : List Int) :
    ((orderedFrom v l).1 = true ↔ (v::l).Pairwise (· < ·)) ∧
    (orderedFrom v l).2 ≤ 4*l.length+2 := by
  induction l generalizing v with
  | nil => simp [orderedFrom]
  | cons x xs ih =>
    obtain ⟨e,b⟩ := ih x
    rw [orderedFrom,List.pairwise_cons]
    split
    · rename_i h
      simp only [e,List.length_cons]
      refine ⟨⟨fun p => ⟨?_,p⟩,fun p => p.2⟩,by omega⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · assumption
      · exact Int.lt_trans h ((List.pairwise_cons.mp p).1 y hy)
    · rename_i h
      simp [h]; omega

def P98.fast (t : Tree) :=
  let a := P94.fast t
  match a.1 with
  | [] => (true,a.2+2)
  | v::vs => let r := orderedFrom v vs; (r.1,a.2+r.2+2)

def StrictBST : Tree → Prop
  | nil => True
  | node v l r =>
    StrictBST l ∧ StrictBST r ∧ (∀ x ∈ inorder l, x < v) ∧ (∀ y ∈ inorder r, v < y)

theorem sorted_iff (t : Tree) : (inorder t).Pairwise (· < ·) ↔ StrictBST t := by
  induction t with
  | nil => simp [inorder,StrictBST]
  | node v l r il ir =>
    simp only [inorder,List.append_assoc,List.singleton_append,List.pairwise_append,
      List.pairwise_cons,StrictBST,il,ir]
    simp only [List.forall_mem_cons]
    grind

theorem P98.verified (t : Tree) :
    ((P98.fast t).1 = true ↔ StrictBST t) ∧ (P98.fast t).2 ≤ 13*size t+6 := by
  rw [← sorted_iff]
  unfold P98.fast
  rw [P94.verified]
  have len := inorder_size t
  cases e : inorder t with
  | nil => simp; omega
  | cons v vs =>
    rw [e,List.length_cons] at len
    have ⟨h,b⟩ := ordered_ok v vs
    exact ⟨h,by simp only;omega⟩

-- Rank in inorder on a strict BST. This executable version first
-- constructs inorder; its bound is linear, not the early-exit bound.
def selectIdx : List Int → Nat → Option Int × Nat
  | [],_ => (none,2)
  | x::_,0 => (some x,3)
  | _::xs,n+1 => let r := selectIdx xs n; (r.1,r.2+4)

theorem idx_ok (xs : List Int) (n : Nat) :
    (selectIdx xs n).1 = xs[n]? ∧ (selectIdx xs n).2 ≤ 4*xs.length+2 := by
  induction xs generalizing n with
  | nil => simp [selectIdx]
  | cons x xs ih =>
    cases n with
    | zero => simp [selectIdx]; omega
    | succ n =>
      obtain ⟨e,b⟩ := ih n
      simp [selectIdx,e]; omega

def P230.fast (t : Tree) (k : Nat) :=
  let a := P94.fast t
  let b := selectIdx a.1 (k-1)
  (b.1,a.2+b.2+2)

theorem P230.verified (t : Tree) (k : Nat) (h : StrictBST t) (hk : 1 ≤ k) (hs : k ≤ size t) :
    (inorder t).Pairwise (· < ·) ∧ (P230.fast t k).1 = some ((inorder t)[k-1]'(by
      rw [inorder_size]; omega)) ∧ (P230.fast t k).2 ≤ 13*size t+6 := by
  unfold P230.fast
  rw [P94.verified]
  obtain ⟨e,b⟩ := idx_ok (inorder t) (k-1)
  rw [inorder_size] at b
  exact ⟨(sorted_iff t).mpr h,e.trans (List.getElem?_eq_getElem _),by simp only;omega⟩

def symmetric : Tree → Tree → Bool × Nat
  | nil,nil => (true,3)
  | node a l r,node b u v =>
    let x := symmetric l v
    let y := symmetric r u
    (a == b && x.1 && y.1,x.2+y.2+10)
  | _,_ => (false,3)

theorem symm_ok (s t : Tree) :
    ((symmetric s t).1 = true ↔ mirror s = t) ∧ (symmetric s t).2 ≤ 13*size s+3 := by
  induction s generalizing t with
  | nil => cases t <;> simp [symmetric,mirror,size]
  | node a l r il ir =>
    cases t with
    | nil => simp [symmetric,mirror,size]
    | node b u v =>
      obtain ⟨e,x⟩ := il v
      obtain ⟨f,y⟩ := ir u
      simp [symmetric,mirror,size,e,f]
      grind

def P101.fast (t : Tree) := symmetric t t
theorem P101.verified (t : Tree) :
    ((P101.fast t).1 = true ↔ mirror t = t) ∧ (P101.fast t).2 ≤ 13*size t+3 := symm_ok t t

#guard (P94.fast sample).1 == [1,2,3]
#guard (P114.fast sample).1 == rightList [2,1,3]
#guard (P98.fast sample).1 && !(P98.fast (mirror sample)).1
#guard (P230.fast sample 3).1 == some 3
#guard !(P101.fast sample).1
end Hot100
