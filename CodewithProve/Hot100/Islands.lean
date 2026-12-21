import CodewithProve.Hot100.Oranges
namespace Hot100.P200
open Net
inductive Path (g : Edges) (x : Nat) : Nat → Prop
  | here : Path g x x
  | more {y z} : Path g x y → z ∈ g y → Path g x z

theorem join {g x y z} (a : Path g x y) (b : Path g y z) : Path g x z := by
  induction b with
  | here => assumption
  | more _ e ih => exact .more ih e

theorem returning (a : Grid) (n w x y : Nat) (h : x ∈ land a n) (p : Path (graph a n w) x y) :
    y ∈ land a n ∧ Path (graph a n w) y x := by
  induction p with
  | here => exact ⟨h,.here⟩
  | @more j z _ e ih =>
    have h' := (active ..).mp ih.1
    simp only [graph,List.mem_filter,P79.adjacent_iff,P79.near,bne_iff_ne] at e
    refine ⟨(active ..).mpr ⟨e.1.1,e.2⟩,join (.more .here ?_) ih.2⟩
    simp only [graph,List.mem_filter,P79.adjacent_iff,P79.near,bne_iff_ne]
    grind

structure State where
  seen : Set
  roots : Nodes
  time : Nat

def components (g : Edges) (n : Nat) : Nodes → State
  | [] => ⟨∅,[],3⟩
  | x::xs =>
    let r := components g n xs
    if x ∈ r.seen then {r with time := r.time+5} else
      let z := flood g (r.seen.insert x) [x] (n+1)
      ⟨z.seen,x::r.roots,r.time+z.time+10⟩

structure Forest (g : Edges) (n : Nat) (l : Nodes) (r : State) : Prop where
  bound : Inside r.seen n
  done : Closed g r.seen
  subset : r.roots ⊆ l
  old : ∀ i ∈ l, i ∈ r.seen
  cover : ∀ i ∈ r.seen, ∃ j ∈ r.roots, Path g j i
  different : r.roots.Pairwise (fun x y => ¬ Path g y x)
  cost : r.time ≤ 102*r.seen.size+12*l.length+3

theorem forest (g : Edges) (n : Nat) (loc : Local g n) (l : Nodes)
    (h : ∀ i ∈ l, i < n) : Forest g n l (components g n l) := by
  induction l with
  | nil => constructor <;> simp [Inside,Closed,components]
  | cons x xs ih =>
    let r := components g n xs
    have a : Forest g n xs r := ih (fun i hi => h i (by simp [hi]))
    rw [components];simp only
    split
    · rename_i hx
      change x ∈ r.seen at hx
      refine ⟨a.bound,a.done,fun i hi => List.mem_cons_of_mem _ (a.subset hi),?_,a.cover,a.different,?_⟩
      · intro i hi;rcases List.mem_cons.mp hi with rfl|u
        · exact hx
        · exact a.old _ u
      · have := a.cost;unfold r at this;simp only [List.length_cons];omega
    · rename_i hx
      change x ∉ r.seen at hx
      have inside : Inside (r.seen.insert x) n := by
        intro i hi
        simp only [Std.HashSet.mem_insert,beq_iff_eq] at hi
        rcases hi with rfl|v
        · exact h _ (by simp)
        · exact a.bound i v
      have pending : Pending g (r.seen.insert x) [x] := by
        refine ⟨by simp,?_⟩
        intro i hi ne j hj
        simp only [Std.HashSet.mem_insert,beq_iff_eq] at hi ⊢
        exact .inr (a.done i (hi.resolve_left (by simp at ne;exact Ne.symm ne)) _ hj)
      have d := finish g loc _ _ inside pending (n+1) (by omega)
      have covered (k i : Nat) (e : grow g (r.seen.insert x) k i) :
          ∃ y ∈ x::r.roots, Path g y i := by
        induction k generalizing i with
        | zero =>
          simp only [grow,Std.HashSet.mem_insert,beq_iff_eq] at e
          rcases e with rfl|v
          · exact ⟨_,List.mem_cons_self,.here⟩
          obtain ⟨y,hy,py⟩ := a.cover i v
          exact ⟨y,List.mem_cons_of_mem _ hy,py⟩
        | succ k ik =>
          rw [grow] at e
          rcases e with e|⟨y,vy,ey⟩
          · exact ik _ e
          obtain ⟨u,hu,pu⟩ := ik y vy
          exact ⟨u,hu,.more pu ey⟩
      refine ⟨d.inside,d.closed,?_,?_,fun i hi => covered _ _ (d.reached i hi),?_,?_⟩
      · exact List.cons_subset_cons _ a.subset
      · intro i hi
        apply d.old
        rcases List.mem_cons.mp hi with rfl|v
        · simp
        · exact Std.HashSet.mem_insert.mpr (.inr (a.old _ v))
      · refine List.pairwise_cons.mpr ⟨?_,a.different⟩
        intro y hy py
        apply hx
        have u := a.old y (a.subset hy)
        clear hx h inside pending d covered
        induction py with
        | here => exact u
        | more _ e ih => exact a.done _ ih _ e
      · have c := d.cost
        have w := a.cost
        rw [Std.HashSet.size_insert,ite_eq_right hx,List.length_singleton] at c
        unfold r at w c;simp only [List.length_cons];omega

def fast (a : Grid) (m w : Nat) :=
  let r := components (graph a (m*w) w) (m*w) (land a (m*w))
  (r.roots.length,r.time+20*(m*w)+4)
theorem verified (a : Grid) (m w : Nat) :
    (∃ reps : Nodes, reps.length = (fast a m w).1 ∧ reps ⊆ land a (m*w) ∧
      reps.Pairwise (fun x y => ¬Path (graph a (m*w) w) x y) ∧
      ∀ i ∈ land a (m*w), ∃ j ∈ reps, Path (graph a (m*w) w) j i) ∧
    (fast a m w).2 ≤ 134*(m*w)+7 := by
  have d := forest _ _ (graph_ok a (m*w) w) (land a (m*w)) (fun i h => ((active ..).mp h).1)
  refine ⟨⟨_,rfl,d.subset,?_,fun i hi => d.cover _ (d.old i hi)⟩,?_⟩
  · apply List.Pairwise.imp_of_mem _ d.different
    intro x y hx _ ne p;exact ne (returning _ _ _ _ _ (d.subset hx) p).2
  · have := d.cost;have := bounded d.bound;have := small a (m*w);simp only [fast];omega
#guard (fast (fun i => #[1,1,0,1,0,1][i]?.getD 0) 2 3).1 == 2
end Hot100.P200
