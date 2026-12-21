import CodewithProve.Hot100.BracketStack
namespace Hot100.P347
abbrev Bins := Std.HashMap Nat (List Int)
def bin (t : Bins) (i : Nat) := t[i]?.getD []
def group (f : Int → Nat) : List Int → Bins
  | [] => ∅
  | x::xs =>
    let b := group f xs
    b.insert (f x) (x::bin b (f x))
theorem exactBin (f : Int → Nat) (a : List Int) (i : Nat) :
    bin (group f a) i = a.filter (fun x => f x == i) := by
  induction a with
  | nil => simp [bin,group]
  | cons x xs ih =>
    unfold bin at *
    by_cases e : f x = i <;> simp [group,bin,Std.HashMap.getElem?_insert,e,ih]

def collect (t : Bins) : Nat → List Int × Nat
  | 0 => ([],2)
  | n+1 =>
    let r := collect t n
    let b := bin t (n+1)
    (b++r.1,r.2+8+8*b.length)
theorem collect_ok (f : Int → Nat) (a : List Int) (d : a.Nodup) (n : Nat) :
    let r := collect (group f a) n
    r.1.Nodup ∧ (∀ x, x ∈ r.1 ↔ x ∈ a ∧ 0 < f x ∧ f x ≤ n) ∧
    r.1.Pairwise (fun x y => f y ≤ f x) ∧ r.2 = 8*n+8*r.1.length+2 := by
  induction n with
  | zero => simp [collect];intros;omega
  | succ n ih =>
    obtain ⟨nd,m,o,w⟩ := ih
    let b := bin (group f a) (n+1)
    have e (x : Int) : x ∈ b ↔ x ∈ a ∧ f x = n+1 := by simp [b,exactBin]
    have u : b.Nodup := by unfold b;rw [exactBin];exact d.sublist List.filter_sublist
    have s : b.Pairwise (fun x y => f y ≤ f x) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj _
      rw [((e _).mp (List.getElem_mem hi)).2,((e _).mp (List.getElem_mem hj)).2]
      exact Nat.le_refl _
    rw [collect]
    refine ⟨List.nodup_append.mpr ⟨u,nd,?_⟩,?_,List.pairwise_append.mpr ⟨s,o,?_⟩,?_⟩
    · intro x hx y hy h;subst y
      have := ((e x).mp hx).2
      have := ((m x).mp hy).2.2
      omega
    · intro x
      change x ∈ b ++ _ ↔ _
      rw [List.mem_append,e,m];by_cases h : x ∈ a <;> simp only [h,true_and,false_and] <;> first | omega | simp
    · intro x hx y hy
      have := ((e x).mp hx).2
      have := ((m y).mp hy).2.2
      omega
    · simp only [List.length_append];omega

def buckets (a : List Int) (k : Nat) :=
  let z := histogram a
  let r := collect (group (freq z.1) z.2.1) a.length
  (r.1.take k,z.2.2+15*z.2.1.length+4*a.length+r.2+5*k+5)
theorem bucket_verified (a : List Int) (k : Nat) (hk : k ≤ (histogram a).2.1.length) :
    (buckets a k).1.length = k ∧ (buckets a k).1.Nodup ∧
    (∀ x ∈ (buckets a k).1, x ∈ a ∧ ∀ y ∈ a, y ∉ (buckets a k).1 → a.count y ≤ a.count x) ∧
    (buckets a k).2 ≤ 52*a.length+10 := by
  obtain ⟨e,d,m,l,c⟩ := counts a
  let f := freq (histogram a).1
  let r := collect (group f (histogram a).2.1) a.length
  obtain ⟨nd,s,o,w⟩ := collect_ok f _ d a.length
  have mem (x : Int) : x ∈ r.1 ↔ x ∈ a := by
    rw [s,m,show f x = _ from e x]
    exact ⟨And.left,fun h => ⟨h,List.count_pos_iff.mpr h,List.count_le_length⟩⟩
  have lo := d.length_le_of_subset (l₂:=r.1) (fun {x} h => (mem x).mpr ((m x).mp h))
  have hi := nd.length_le_of_subset (l₂:=a) (fun {x} h => (mem x).mp h)
  have sep : ∀ x ∈ r.1.take k, ∀ y ∈ r.1.drop k, f y ≤ f x :=
    (List.pairwise_append.mp (show (r.1.take k ++ r.1.drop k).Pairwise (fun x y => f y ≤ f x) by
      rw [List.take_append_drop];exact o)).2.2
  change (r.1.take k).length = k ∧ (r.1.take k).Nodup ∧
    (∀ x ∈ r.1.take k, x ∈ a ∧ ∀ y ∈ a, y ∉ r.1.take k → a.count y ≤ a.count x) ∧ _
  refine ⟨by rw [List.length_take];omega,(List.take_sublist ..).nodup nd,?_,?_⟩
  · intro x hx
    refine ⟨(mem x).mp ((List.take_prefix ..).mem hx),?_⟩
    intro y hy nh
    have he := (mem y).mpr hy
    rw [← List.take_append_drop k r.1,List.mem_append] at he
    simpa [f,e] using sep _ hx _ (he.resolve_left nh)
  · simp only [buckets];unfold f at w hi;omega
#guard (buckets [1,2,1,3,1,2] 2).1 == [1,2]
end Hot100.P347
