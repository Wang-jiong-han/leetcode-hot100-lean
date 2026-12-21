import CodewithProve.Hot100.Jump
namespace Hot100
open Tree
namespace P108
-- Consume n sorted values in order. The caller retains the unused suffix.
def buildN (n : Nat) (a : List Int) : Tree × List Int × Nat :=
  if n = 0 then (.nil,a,2) else
    let k := n/2
    let l := buildN k a
    let r := buildN (n-(k+1)) l.2.1.tail
    (node (l.2.1.headD 0) l.1 r.1,r.2.1,l.2.2+r.2.2+12)
termination_by n
decreasing_by all_goals omega

theorem consume (a rest : List Int) :
    buildN a.length (a++rest) = ((run a).1,rest,14*a.length+2) := by
  by_cases h : a = []
  · simp [h,buildN,run,build]
  have ha := List.length_pos_iff.mpr h
  let k := a.length/2
  have hk : k < a.length := by unfold k; omega
  have hl : (a.take k).length = k := by simp; omega
  have hr : (a.drop (k+1)).length = a.length-(k+1) := by simp
  have left := consume (a.take k) (a.drop k ++ rest)
  rw [hl,← List.append_assoc,List.take_append_drop] at left
  have right := consume (a.drop (k+1)) rest
  rw [hr] at right
  have root : (run a).1 = node (a.getD k 0) (run (a.take k)).1 (run (a.drop (k+1))).1 :=
    splitAtRoot (fun _ xs => xs.length / 2) [] a h hk
  rw [buildN,ite_eq_right (by omega),root]
  change buildN k (a++rest) = _ at left
  simp only [show a.length / 2 = k from rfl,left,List.drop_eq_getElem_cons hk,
    List.cons_append,List.tail_cons,List.headD_cons,right,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk,Option.getD_some]
  congr 2 <;> omega
termination_by a.length
decreasing_by all_goals simp; omega

def fast (a : List Int) :=
  let r := buildN a.length a
  (r.1,r.2.2+3*a.length+2)
theorem verified (a : List Int) (h : a.Pairwise (· < ·)) :
    inorder (fast a).1 = a ∧ StrictBST (fast a).1 ∧ Balanced (fast a).1 ∧
    (fast a).2 = 17*a.length+4 := by
  have e := consume a []
  rw [List.append_nil] at e
  simp [fast,e,← sorted_iff,correct,h,(balance a).1]
  omega
#guard (fast [1,2,3]).1 == sample
end P108

namespace P105
-- A delimiter is the first inorder key just beyond this subtree.
-- During the two calls both streams advance, with no index search.
def parse : Nat → Option Int → List Int → List Int → (Tree × List Int × List Int) × Nat
  | 0,_,p,s => ((.nil,p,s),3)
  | d+1,stop,p,s =>
    if s.head? == stop then ((.nil,p,s),3) else
      let v := p.headD 0
      let l := parse d (some v) p.tail s
      let r := parse d stop l.1.2.1 l.1.2.2.tail
      ((node v l.1.1 r.1.1,r.1.2.1,r.1.2.2),l.2+r.2+15)

theorem parse_ok (t : Tree) (d : Nat) (p s : List Int)
    (enough : size t ≤ d) (uniq : (inorder t).Nodup)
    (outside : ∀ v ∈ inorder t, some v ≠ s.head?) :
    parse d s.head? (preorder t ++ p) (inorder t ++ s) =
      ((t,p,s),18*size t+3) := by
  induction t generalizing d p s with
  | nil => cases d <;> simp [parse,inorder,preorder,size]
  | node v l r il ir =>
    cases d with
    | zero => simp [size] at enough
    | succ d =>
      simp only [inorder,List.append_assoc,List.singleton_append] at uniq outside ⊢
      obtain ⟨hl,hr,dis⟩ := List.nodup_append.mp uniq
      have dif : (inorder l ++ v::inorder r ++ s).head? ≠ s.head? := by
        cases h : inorder l with
        | nil => simpa using outside v (by simp [h])
        | cons x xs => simpa using outside x (by simp [h])
      have left := il d (preorder r ++ p) (v::(inorder r ++ s)) (by simp [size] at enough;omega)
        hl (fun x hx e => dis x hx v (by simp) (Option.some.inj e))
      have right := ir d p s (by simp [size] at enough;omega) (List.nodup_cons.mp hr).2
        (fun x hx => outside x (by simp [hx]))
      rw [parse,ite_eq_right (by simpa only [beq_iff_eq,List.append_assoc] using dif)]
      simp only [preorder,List.cons_append,List.headD_cons,List.tail_cons,List.append_assoc,
        List.head?_cons] at left ⊢
      simp only [left,List.tail_cons,right,size]
      congr 1;omega
def fast (p s : List Int) :=
  let z := parse p.length none p s
  (z.1.1,z.2+3*p.length+2)
theorem verified (t : Tree) (uniq : (inorder t).Nodup) :
    fast (preorder t) (inorder t) = (t,21*size t+5) := by
  have len : (preorder t).length = size t := by clear uniq; induction t <;> simp_all [preorder,size] <;> omega
  have z := parse_ok t (size t) [] [] (by omega) uniq (by simp)
  simp only [List.append_nil,List.head?_nil] at z
  simp only [fast,len,z];congr 1;omega
#guard (fast [2,1,3] [1,2,3]).1 == sample
end P105
end Hot100
