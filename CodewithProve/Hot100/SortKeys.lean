import CodewithProve.Hot100.Median
namespace Hot100
-- All keys in this sorter are constant-time integer projections.
def keyed {α : Type} (key : α → Int) (a : List α) : List α × Nat :=
  if a.length ≤ 1 then (a,6) else
    let k := a.length/2
    let l := keyed key (a.take k)
    let r := keyed key (a.drop k)
    (List.merge l.1 r.1 (fun x y => decide (key x ≤ key y)),
      l.2+r.2+20*a.length+8)
termination_by a.length
decreasing_by all_goals simp;omega

theorem sortedKeys {α : Type} (key : α → Int) (a : List α) (q : Nat) (h : a.length ≤ 2^q) :
    (keyed key a).1.Perm a ∧ (keyed key a).1.Pairwise (fun x y => key x ≤ key y) ∧
    (keyed key a).2 ≤ 30*a.length*q+6 := by
  induction q generalizing a with
  | zero =>
    simp at h
    rw [keyed,ite_eq_left h]
    match a with
    | [] => simp
    | [_] => simp
    | _::_::_ => simp at h
  | succ q ih =>
    rw [keyed]
    split
    · match a with
      | [] => simp
      | [_] => simp
      | _::_::_ => simp_all
    · rw [Nat.pow_succ] at h
      let k := a.length/2
      obtain ⟨pl,sl,wl⟩ := ih (a.take k) (by simp [k];omega)
      obtain ⟨pr,sr,wr⟩ := ih (a.drop k) (by simp [k];omega)
      have eq : a.take k ++ a.drop k = a := List.take_append_drop .. 
      refine ⟨(List.merge_perm_append _).trans ((pl.append pr).trans (by rw [eq])),?_,?_⟩
      · have ord := List.pairwise_merge (le := fun x y => decide (key x ≤ key y))
          (by simp;intros;omega) (by simp;intros;omega) _ _ (by simpa using sl) (by simpa using sr)
        simpa using ord
      · have e : 30*a.length*q = 30*(a.take k).length*q+30*(a.drop k).length*q := by
          rw [← Nat.add_mul,← Nat.mul_add,← List.length_append,eq]
        unfold k at wl wr e
        simp only [Nat.mul_succ,e]
        omega

namespace P56
def fast (a : List Interval) :=
  let r := keyed Prod.fst a
  let z := drive step [] r.1
  (z.1.reverse,r.2+18*z.2+4)

theorem verified (a : List Interval) (valid : ∀ i ∈ a, i.1 ≤ i.2)
    (q : Nat) (h : a.length ≤ 2^q) :
    separated (fast a).1.reverse ∧ (∀ z, covers (fast a).1 z ↔ covers a z) ∧
    (fast a).2 ≤ 30*a.length*q+18*a.length+10 := by
  obtain ⟨perm,ord,c⟩ := sortedKeys Prod.fst a q h
  obtain ⟨s,e⟩ := finish [] _ (by simp [separated]) (by simp [ready]) ord
    (fun i hi => valid i (perm.mem_iff.mp hi))
  simp only [fast,List.reverse_reverse,commands,perm.length_eq]
  refine ⟨s,?_,by omega⟩
  intro z
  have he := e z
  simp [covers,perm.mem_iff] at he ⊢
  exact he
#guard (fast [(1,3),(8,10),(2,6)]).1 == [(1,6),(8,10)]
end P56

namespace P215
def fast (a : List Int) (k : Nat) :=
  let r := P148.fast a
  (r.1.getD (a.length-k) 0,r.2+8*a.length+4)
theorem verified (a : List Int) (k q : Nat) (hk : 1 ≤ k) (ha : k ≤ a.length)
    (h : a.length ≤ 2^q) :
    (∃ l r, a.Perm (l ++ (fast a k).1 :: r) ∧ r.length+1 = k ∧
      (∀ x ∈ l, x ≤ (fast a k).1) ∧ (∀ y ∈ r, (fast a k).1 ≤ y)) ∧
    (fast a k).2 ≤ 36*a.length+8*a.length*q+9 := by
  obtain ⟨⟨p,o⟩,w⟩ := P148.verified a q h
  let s := (P148.fast a).1
  let i := a.length-k
  have len : s.length = a.length := p.length_eq
  have hi : i < s.length := by unfold i;omega
  have e : s.take i ++ (fast a k).1 :: s.drop (i+1) = s := by
    change s.take i ++ s.getD i 0 :: s.drop (i+1) = s
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,
      ← List.drop_eq_getElem_cons hi,List.take_append_drop]
  have ho : (s.take i ++ (fast a k).1 :: s.drop (i+1)).Pairwise (· ≤ ·) := e.symm ▸
    (show s.Pairwise (· ≤ ·) from o)
  obtain ⟨_,r,g⟩ := List.pairwise_append.mp ho
  exact ⟨⟨s.take i,s.drop (i+1),by rw [e];exact p.symm,
    by simp [i,len];omega,fun x hx => g x hx _ (by simp),(List.pairwise_cons.mp r).1⟩,
    by simp only [fast];omega⟩
#guard (fast [3,2,1,5,6,4] 2).1 == 5
end P215
end Hot100
