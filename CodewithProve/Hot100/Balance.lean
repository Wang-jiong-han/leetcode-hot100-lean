import CodewithProve.Hot100.Trees
namespace Hot100
open Tree

theorem splitAtRoot (f : List Int → List Int → Nat) (p xs : List Int)
    (h : xs ≠ []) (hi : f p xs < xs.length) :
    (build f p xs).1 = node (xs.getD (f p xs) 0)
      (build f p.tail (xs.take (f p xs))).1
      (build f (p.drop (f p xs + 1)) (xs.drop (f p xs + 1))).1 := by
  cases xs with
  | nil => contradiction
  | cons x t =>
    rw [build]
    rw [List.length_cons] at hi
    simp only [Nat.min_eq_left (Nat.le_of_lt_succ hi)]

theorem lengths (t : Tree) : (preorder t).length = (inorder t).length := by
  induction t <;> simp_all [preorder,inorder] <;> omega

theorem P105.rebuild (t : Tree) (extra : List Int) (h : (inorder t).Nodup) :
    (run (preorder t ++ extra) (inorder t)).1 = t := by
  induction t generalizing extra with
  | nil => simp [preorder,inorder,run,build]
  | node x l r a b =>
    simp only [inorder,List.append_assoc,List.singleton_append] at h
    obtain ⟨u,v,m⟩ := List.nodup_append.mp h
    have ne : x ∉ inorder l := fun h => m _ h _ List.mem_cons_self rfl
    let p := x::(preorder l ++ (preorder r ++ extra))
    let xs := inorder l ++ x::inorder r
    have e : pivot p xs = (inorder l).length := by simp [pivot,p,xs,List.idxOf_append,ne]
    have hi : pivot p xs < xs.length := by rw [e];simp [xs]
    simp only [preorder,inorder,List.append_assoc,List.cons_append,List.nil_append,run]
    change (build pivot p xs).1 = _
    rw [splitAtRoot pivot p xs (by simp [xs]) hi,e]
    have eq : p.drop ((inorder l).length+1) = preorder r ++ extra := by
      unfold p;rw [List.drop_succ_cons,← lengths,List.drop_append_length]
    have ex : xs.drop ((inorder l).length+1) = inorder r := by
      unfold xs;rw [← List.drop_drop,List.drop_append_length]
      rfl
    simp only [eq,ex,xs,List.take_append_length,p,List.tail_cons,
      List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,
      List.getElem?_cons_zero,Option.getD_some]
    unfold run at a b;rw [a _ u,b _ (List.nodup_cons.mp v).2]

theorem P105.reconstruct (t : Tree) (h : (inorder t).Nodup) :
    (run (preorder t) (inorder t)).1 = t := by
  simpa using rebuild t [] h

def Balanced : Tree → Prop
  | nil => True
  | node _ l r => Balanced l ∧ Balanced r ∧ height l ≤ height r + 1 ∧ height r ≤ height l + 1

theorem gap {a b n m : Nat} (ha : 2 ^ a ≤ 2 * n + 1) (hb : m < 2 ^ b)
    (h : n ≤ m + 1) : a ≤ b + 1 := by
  apply Nat.le_of_not_gt;intro z
  have e := Nat.pow_le_pow_right (n:=2) (by decide) (show b+2 ≤ a by omega)
  rw [Nat.pow_succ,Nat.pow_succ] at e
  omega

theorem P108.balance (xs : List Int) :
    Balanced (run xs).1 ∧ xs.length < 2 ^ height (run xs).1 ∧
    2 ^ height (run xs).1 ≤ 2 * xs.length + if xs.length = 0 then 1 else 0 := by
  by_cases he : xs = []
  · simp [he,run,build,Balanced,height]
  have pos := List.length_pos_iff.mpr he
  let k := xs.length/2
  have hk : k < xs.length := by unfold k;omega
  let l := xs.take k
  let r := xs.drop (k+1)
  have ll : l.length = xs.length/2 := by simp [l,k];omega
  have lr : r.length = xs.length-(xs.length/2+1) := by simp [r,k]
  have root : (run xs).1 = node (xs.getD k 0) (run l).1 (run r).1 :=
    splitAtRoot (fun _ xs => xs.length / 2) [] xs he hk
  obtain ⟨a,b,c⟩ := balance l
  obtain ⟨u,v,w⟩ := balance r
  have c' : 2 ^ height (run l).1 ≤ xs.length := by split at c <;> omega
  have w' : 2 ^ height (run r).1 ≤ xs.length := by split at w <;> omega
  rw [root,Balanced,height,Nat.pow_succ]
  refine ⟨⟨a,u,gap (n:=l.length) (by split at c <;> omega) v (by omega),
    gap (n:=r.length) (by split at w <;> omega) b (by omega)⟩,?_,?_⟩
  · have e := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_max_left (height (run l).1) (height (run r).1))
    omega
  · cases Nat.le_total (height (run l).1) (height (run r).1) with
    | inl h => rw [Nat.max_eq_right h];omega
    | inr h => rw [Nat.max_eq_left h];omega
termination_by xs.length
decreasing_by all_goals simp;omega
end Hot100
