import CodewithProve.Hot100.Buckets
namespace Hot100.P215
open Leftist
-- A counter avoids traversing the heap to determine if it is full.
def keep (k : Nat) : List Int → H × Nat × Nat
  | [] => (.nil,0,3)
  | x::xs =>
    let z := keep k xs
    if z.2.1 < k then
      let t := push false x z.1
      (t.1,z.2.1+1,z.2.2+t.2+8)
    else
      let t := both false x z.1
      (t.2.1,z.2.1,z.2.2+t.2.2+8)

private theorem cut {l r s : List Int} {x v : Int} (p : (v::s).Perm (x::r))
    (h : below false v s) (c : P295.cross l r) :
    P295.cross (v::l) s := by
  intro y hy z hz
  rcases List.mem_cons.mp hy with rfl|m
  · exact h _ hz
  · rcases List.mem_cons.mp (p.mem_iff.mp List.mem_cons_self) with e|e
    · subst v
      exact c _ m _ (p.cons_inv.mem_iff.mp hz)
    · exact Int.le_trans (c _ m _ e) (h _ hz)

theorem keep_ok (a : List Int) (k : Nat) :
    let z := keep k a
    ok false z.1 ∧ (vals z.1).length = z.2.1 ∧ z.2.1 = min k a.length ∧
    (∃ l, (l++vals z.1).Perm a ∧ P295.cross l (vals z.1)) ∧
    z.2.2 ≤ a.length*(60*(k+1).log2+76)+3 := by
  induction a with
  | nil => simp [keep,ok,vals,P295.cross]
  | cons x xs ih =>
    obtain ⟨o,b,e,⟨l,p,c⟩,w⟩ := ih
    have m := p.length_eq
    rw [List.length_append] at m
    have lim : (vals (keep k xs).1).length < k+1 := by omega
    rw [keep]
    split
    · have el : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst l
      obtain ⟨u,t,r⟩ := push_ok x o lim
      have q := t.length_eq
      rw [List.length_cons] at q
      exact ⟨u,by dsimp only;omega,by simp only [List.length_cons];omega,
        ⟨[],t.trans (p.cons x),by simp [P295.cross]⟩,by simp only [List.length_cons,Nat.succ_mul xs.length];omega⟩
    · obtain ⟨u,t,h,r⟩ := both_ok x o lim
      have q := t.length_eq
      simp only [List.length_cons] at q
      have j := (t.append_left l).trans (List.perm_middle.trans (p.cons x))
      exact ⟨u,by dsimp only;omega,by simp only [List.length_cons];omega,
        ⟨_::l,List.perm_middle.symm.trans j,cut t h c⟩,by simp only [List.length_cons,Nat.succ_mul xs.length];omega⟩

def selectK (a : List Int) (k : Nat) :=
  let z := keep k a
  (top z.1,z.2.2+4)

theorem heap_verified (a : List Int) (k : Nat) (hk : 1 ≤ k) (ha : k ≤ a.length) :
    (∃ l r, a.Perm (l ++ (selectK a k).1 :: r) ∧ r.length+1 = k ∧
      (∀ x ∈ l, x ≤ (selectK a k).1) ∧ (∀ y ∈ r, (selectK a k).1 ≤ y)) ∧
    (selectK a k).2 ≤ a.length*(60*(k+1).log2+76)+7 := by
  obtain ⟨o,b,e,⟨l,p,c⟩,w⟩ := keep_ok a k
  obtain ⟨m,h⟩ := extremum o (by omega)
  refine ⟨⟨l,_,p.symm.trans ((List.perm_cons_erase m).append_left _),?_,
    fun x hx => c _ hx _ m,fun y hy => h _ (List.mem_of_mem_erase hy)⟩,by simp only [selectK];omega⟩
  rw [List.length_erase_of_mem m];omega
#guard (selectK [3,2,1,5,6,4] 2).1 == 5
#guard (selectK [1,9,9,2,3] 2).1 == 9
end Hot100.P215
