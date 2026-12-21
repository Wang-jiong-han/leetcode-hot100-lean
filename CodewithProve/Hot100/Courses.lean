import CodewithProve.Hot100.Degrees
namespace Hot100.P207
open Net

def kahn (g : Edges) (d : Table) (q : Nodes) : Nat → Bool × Nat
  | 0 => (true,2)
  | n+1 => match q with
    | [] => (false,2)
    | x::qs =>
      let z := release d (g x)
      let r := kahn g z.1 (z.2.1++qs) n
      (r.1,r.2+z.2.2+5*z.2.1.length+8)

private theorem nextQ (x : Nat) (s old l rest qs fresh : Nodes)
    (hd : s.Nodup) (hq : (x::qs).Nodup)
    (eq : ∀ v, v ∈ x::qs ↔ v ∈ s ∧ v ∉ old)
    (hp : old.Perm (l++rest)) (cl : ∀ v ∈ old, v ∈ s)
    (nd : fresh.Nodup) (ef : ∀ v, v ∈ fresh ↔ v ∈ l ∧ v ∉ rest) :
    (fresh++qs).Nodup ∧ (∀ v, v ∈ fresh++qs ↔ v ∈ s.erase x ∧ v ∉ rest) ∧
    ∀ v ∈ rest, v ∈ s.erase x := by
  obtain ⟨nx,dq⟩ := List.nodup_cons.mp hq
  have zero := ((eq x).mp (by simp)).2
  have oldEq (v : Nat) : v ∈ old ↔ v ∈ l ∨ v ∈ rest := hp.mem_iff.trans List.mem_append
  have sub (v : Nat) (hv : v ∈ old) : v ∈ s.erase x :=
    hd.mem_erase_iff.mpr ⟨fun e => zero (e ▸ hv),cl _ hv⟩
  refine ⟨List.nodup_append.mpr ⟨nd,dq,?_⟩,?_,fun v h => sub _ ((oldEq v).mpr (.inr h))⟩
  · intro a ha b hb he;subst b
    exact ((eq a).mp (List.mem_cons_of_mem _ hb)).2 ((oldEq a).mpr (.inl ((ef a).mp ha).1))
  · intro v
    rw [List.mem_append,ef]
    constructor
    · rintro (⟨h,k⟩|h)
      · exact ⟨sub _ ((oldEq v).mpr (.inl h)),k⟩
      · obtain ⟨a,b⟩ := (eq v).mp (List.mem_cons_of_mem _ h)
        exact ⟨hd.mem_erase_iff.mpr ⟨fun e => nx (e ▸ h),a⟩,fun m => b ((oldEq v).mpr (.inr m))⟩
    · rintro ⟨h,k⟩
      obtain ⟨a,b⟩ := hd.mem_erase_iff.mp h
      by_cases m : v ∈ l
      · exact .inl ⟨m,k⟩
      · exact .inr ((List.mem_cons.mp ((eq v).mpr ⟨b,by rw [oldEq];simp [m,k]⟩)).resolve_left a)

theorem kahn_ok (g : Edges) (n : Nat) (s : Nodes) (d : Table) (q : Nodes)
    (hd : s.Nodup) (len : s.length = n) (cl : ∀ v ∈ s.flatMap g, v ∈ s)
    (counts : ∀ v, deg d v = (s.flatMap g).count v)
    (hq : q.Nodup) (eq : ∀ v, v ∈ q ↔ v ∈ s ∧ v ∉ s.flatMap g) :
    ((kahn g d q n).1 = true ↔ Schedule g s) ∧
    (kahn g d q n).2 ≤ 10*n+20*(s.flatMap g).length+2 := by
  induction n generalizing s d q with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero len
    subst s;simp [kahn,Schedule]
  | succ n ih =>
    cases q with
    | nil =>
      have no (h : Schedule g s) : False := by
        obtain ⟨v,a,b⟩ := sourceExists g s h (by intro e;subst s;simp at len)
        exact List.not_mem_nil ((eq v).mpr ⟨a,b⟩)
      simp [kahn];exact no
    | cons x qs =>
      obtain ⟨hx,zero⟩ := (eq x).mp (by simp)
      have hp := (List.perm_cons_erase hx).flatMap_right g
      rw [List.flatMap_cons] at hp
      obtain ⟨u,nd,e,w,l⟩ := released d (g x) ((s.erase x).flatMap g)
        (fun v => (counts v).trans (hp.count_eq v))
      obtain ⟨a,b,c⟩ := nextQ _ _ _ _ _ _ _ hd hq eq hp cl nd e
      obtain ⟨r,t⟩ := ih _ _ _ (hd.erase x) (by rw [List.length_erase_of_mem hx,len];omega) c u a b
      rw [kahn,remove g s x hx zero]
      refine ⟨r,?_⟩
      have len' := hp.length_eq
      rw [List.length_append] at len'
      dsimp only
      omega

def fast (g : Edges) (n : Nat) :=
  let s := List.range n
  let arcs := s.flatMap g
  let d := histogram arcs
  let r := kahn g d (s.filter fun v => deg d v == 0) n
  (r.1,r.2+20*n+15*arcs.length+6)

theorem verified (g : Edges) (n : Nat) (h : ∀ i < n, ∀ j ∈ g i, j < n) :
    ((fast g n).1 = true ↔ Schedule g (List.range n)) ∧
    (fast g n).2 ≤ 30*n+35*((List.range n).flatMap g).length+8 := by
  have cl : ∀ v ∈ (List.range n).flatMap g, v ∈ List.range n := by
    intro v hv
    obtain ⟨i,hi,m⟩ := List.mem_flatMap.mp hv
    exact List.mem_range.mpr (h i (List.mem_range.mp hi) v m)
  have run' := kahn_ok g n _ (histogram ((List.range n).flatMap g))
    ((List.range n).filter fun v => deg (histogram ((List.range n).flatMap g)) v == 0)
    List.nodup_range List.length_range cl (degrees _)
    (List.nodup_range.sublist List.filter_sublist) (by simp [degrees,List.count_eq_zero])
  unfold fast
  exact ⟨run'.1,by dsimp only;omega⟩
#guard (fast (fun x => if x = 0 then [1] else []) 2).1
#guard !(fast (fun x => [1-x]) 2).1
end Hot100.P207
