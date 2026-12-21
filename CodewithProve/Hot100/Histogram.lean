import CodewithProve.Hot100.Span
namespace Hot100.P84
open Stack
abbrev H := List Nat
def tall (v x : Nat) := decide (v ≤ x)
def areas : H → H → H → H
  | x::xs,l::ls,r::rs => (x*(l+1+r))::areas xs ls rs
  | _,_,_ => []

theorem positions (a b c : H) (i x l r : Nat)
    (ha : a[i]? = some x) (hb : b[i]? = some l) (hc : c[i]? = some r) :
    (areas a b c)[i]? = some (x*(l+1+r)) := by
  induction i generalizing a b c with
  | zero => cases a <;> cases b <;> cases c <;> simp_all [areas]
  | succ i ih =>
    cases a <;> cases b <;> cases c <;> simp [areas] at * <;> exact ih _ _ _ ha hb hc

theorem size_le (a b c : H) : (areas a b c).length ≤ a.length := by
  induction a generalizing b c <;> cases b <;> cases c <;> simp_all [areas]

def extent (x : Nat) (l r : H) := x*(span tall x l.reverse+1+span tall x r)
def scores (a : H) := areas a (lens tall a.reverse).reverse (lens tall a)

theorem pivot (l r : H) (x : Nat) :
    (scores (l++x::r))[l.length]? = some (extent x l r) := by
  have atRight (u v : H) : (lens tall (u++x::v))[u.length]? = some (span tall x v) := by
    induction u <;> simp_all [lens]
  have atLeft : (lens tall (l++x::r).reverse).reverse[l.length]? =
      some (span tall x l.reverse) := by
    rw [List.getElem?_reverse (by simp;omega),Stack.length,List.length_reverse,List.length_append,
      List.length_cons,show l.length+(r.length+1)-1-l.length=r.length by omega]
    simpa using atRight r.reverse l.reverse
  exact positions _ _ _ _ _ _ _ (by simp) atLeft (atRight ..)

theorem candidates (a : H) (v : Nat) :
    v ∈ scores a ↔ ∃ l r x, a = l++x::r ∧ v = extent x l r := by
  constructor
  · intro hv
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hv
    have lt := Nat.lt_of_lt_of_le hi (size_le ..)
    have e := List.take_append_drop i a
    rw [List.drop_eq_getElem_cons lt] at e
    refine ⟨_,_,_,e.symm,?_⟩
    have s := pivot (a.take i) (a.drop (i+1)) a[i]
    rw [e,List.length_take,Nat.min_eq_left (by omega),List.getElem?_eq_getElem hi,he] at s
    exact Option.some.inj s
  · rintro ⟨l,r,x,rfl,rfl⟩
    exact List.mem_iff_getElem?.mpr ⟨_,pivot ..⟩

def Rect (a : H) (v : Nat) :=
  ∃ s : H, s <:+: a ∧ ∃ x : Nat, (∀ y ∈ s, x ≤ y) ∧ v = x*s.length

theorem possible (a : H) (v : Nat) (h : v ∈ scores a) : Rect a v := by
  obtain ⟨l,r,x,rfl,rfl⟩ := (candidates a v).mp h
  let p := l.reverse.takeWhile (tall x)
  let q := r.takeWhile (tall x)
  obtain ⟨u,hu⟩ : p <+: l.reverse := List.takeWhile_prefix ..
  obtain ⟨w,hw⟩ : q <+: r := List.takeWhile_prefix ..
  have el : l = u.reverse ++ p.reverse := by simpa using congrArg List.reverse hu.symm
  refine ⟨p.reverse++x::q,⟨u.reverse,w,by rw [el,← hw];simp⟩,x,?_,?_⟩
  · have hp : ∀ y ∈ p, tall x y = true := List.all_eq_true.mp List.all_takeWhile
    have hq : ∀ y ∈ q, tall x y = true := List.all_eq_true.mp List.all_takeWhile
    simp [tall] at hp hq
    simp; grind
  · simp only [List.length_append,List.length_cons,List.length_reverse,extent,span,p,q]
    congr 1;omega

theorem dominates (a : H) (v : Nat) (h : Rect a v) (ne : v ≠ 0) :
    ∃ y ∈ scores a, v ≤ y := by
  obtain ⟨s,⟨u,w,rfl⟩,z,hs,rfl⟩ := h
  have nz : s ≠ [] := by intro e;simp [e] at ne
  obtain ⟨mem,small⟩ := List.min?_eq_some_iff.mp (List.min?_eq_some_min nz)
  generalize s.min nz = x at mem small
  have zx := hs x mem
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp mem
  refine ⟨extent x (u++l) (r++w),(candidates ..).mpr ⟨_,_,_,by simp,rfl⟩,Nat.mul_le_mul zx ?_⟩
  have hl : ∀ y ∈ l.reverse, tall x y = true := by
    intro y hy; simp at hy;simpa [tall] using small y (by simp [hy])
  have hr : ∀ y ∈ r, tall x y = true := by
    intro y hy;simpa [tall] using small y (by simp [hy])
  simp only [span,List.reverse_append,List.takeWhile_append_of_pos hl,
    List.takeWhile_append_of_pos hr,List.length_append,List.length_cons,List.length_reverse]
  omega

def fast (a : H) :=
  let l := sweep tall a.reverse
  let r := sweep tall a
  ((areas a l.2.1.reverse r.2.1).foldl max 0,l.2.2+r.2.2+28*a.length+5)

theorem verified (a : H) :
    Rect a (fast a).1 ∧ (∀ v, Rect a v → v ≤ (fast a).1) ∧ (fast a).2 ≤ 66*a.length+9 := by
  have tr : Transitive tall := by unfold Transitive tall;simp;intros;omega
  obtain ⟨_,l,wl⟩ := spec tall tr a.reverse
  obtain ⟨_,r,wr⟩ := spec tall tr a
  rw [List.length_reverse] at wl
  simp only [fast,l,r,List.foldl_max]
  have zero : Rect a 0 := ⟨[],by simp,0,by simp⟩
  refine ⟨?_,?_,by omega⟩
  · change Rect a (max 0 ((scores a).max?.getD 0))
    rw [Nat.zero_max]
    cases e : (scores a).max? with
    | none => exact zero
    | some v => exact possible _ _ (List.max?_eq_some_iff.mp e).1
  · intro v hv
    by_cases h : v = 0
    · omega
    obtain ⟨y,hy,le⟩ := dominates _ _ hv h
    change v ≤ max 0 ((scores a).max?.getD 0)
    cases e : (scores a).max? with
    | none => rw [List.max?_eq_none_iff.mp e] at hy;contradiction
    | some z =>
      have := (List.max?_eq_some_iff.mp e).2 y hy
      simp;omega
#guard (fast [2,1,5,6,2,3]).1 == 10
end Hot100.P84
