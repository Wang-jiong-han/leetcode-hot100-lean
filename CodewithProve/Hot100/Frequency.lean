import CodewithProve.Hot100.MaxQueue
namespace Hot100.P347
def histogram : List Int → Counts × List Int × Nat
  | [] => (∅,[],3)
  | x::xs =>
    let r := histogram xs
    (bump r.1 x,if freq r.1 x = 0 then x::r.2.1 else r.2.1,r.2.2+12)

theorem counts (a : List Int) :
    let r := histogram a
    (∀ x, freq r.1 x = a.count x) ∧ r.2.1.Nodup ∧ (∀ x, x ∈ r.2.1 ↔ x ∈ a) ∧
    r.2.1.length ≤ a.length ∧ r.2.2 = 12*a.length+3 := by
  induction a with
  | nil => simp [histogram,freq]
  | cons x xs ih =>
    obtain ⟨e,d,m,l,c⟩ := ih
    simp only [histogram,bumped,e,c,List.length_cons]
    refine ⟨fun y => by rw [List.count_cons]; simp,?_,?_,?_,by omega⟩
    · split <;> simp_all [List.count_eq_zero]
    · intro y;split <;> simp [m] <;> grind [List.count_eq_zero]
    · split
      · simp only [List.length_cons];omega
      · omega

def fast (a : List Int) (k : Nat) :=
  let z := histogram a
  let r := keyed (fun x => -(freq z.1 x : Int)) z.2.1
  (r.1.take k,z.2.2+r.2+5*k+3)

theorem verified (a : List Int) (k q : Nat) (hk : k ≤ (histogram a).2.1.length)
    (h : (histogram a).2.1.length ≤ 2^q) :
    (fast a k).1.length = k ∧ (fast a k).1.Nodup ∧
    (∀ x ∈ (fast a k).1, x ∈ a ∧ ∀ y ∈ a, y ∉ (fast a k).1 → a.count y ≤ a.count x) ∧
    (fast a k).2 ≤ 12*a.length+30*(histogram a).2.1.length*q+5*k+12 := by
  obtain ⟨e,d,m,l,c⟩ := counts a
  let f := fun x => -(freq (histogram a).1 x : Int)
  obtain ⟨p,o,w⟩ := sortedKeys f (histogram a).2.1 q (by omega)
  let u := (keyed f (histogram a).2.1).1
  have le : u.length = (histogram a).2.1.length := p.length_eq
  have nd : u.Nodup := p.symm.nodup d
  have mem (x : Int) : x ∈ u ↔ x ∈ a := p.mem_iff.trans (m x)
  have sep : ∀ x ∈ u.take k, ∀ y ∈ u.drop k, f x ≤ f y := by
    apply (List.pairwise_append.mp (show (u.take k ++ u.drop k).Pairwise (fun x y => f x ≤ f y) by
      rw [List.take_append_drop]; exact o)).2.2
  change (u.take k).length = k ∧ (u.take k).Nodup ∧
    (∀ x ∈ u.take k, x ∈ a ∧ ∀ y ∈ a, y ∉ u.take k → a.count y ≤ a.count x) ∧
    (histogram a).2.2+(keyed f (histogram a).2.1).2+5*k+3 ≤ _
  refine ⟨by simp [le,hk],(List.take_sublist ..).nodup nd,?_,by omega⟩
  intro x hx
  refine ⟨(mem x).mp ((List.take_prefix ..).mem hx),?_⟩
  intro y hy nh
  have he := (mem y).mpr hy
  rw [← List.take_append_drop k u,List.mem_append] at he
  have z := sep _ hx _ (he.resolve_left nh)
  simpa [f,e] using z
#guard (fast [1,2,1,3,1,2] 2).1 == [1,2]
end Hot100.P347
