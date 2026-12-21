import CodewithProve.Hot100.Permutation
namespace Hot100.Net
abbrev Set := Std.HashSet Nat
abbrev Nodes := List Nat
abbrev Edges := Nat → Nodes

theorem uniq (s : Set) : s.toList.Nodup := by
  simpa [List.Nodup] using (Std.HashSet.distinct_toList (m:=s))
def Inside (s : Set) (n : Nat) := ∀ i ∈ s, i < n
theorem bounded {s : Set} {n : Nat} (h : Inside s n) : s.size ≤ n := by
  have sub : s.toList ⊆ List.range n := fun i hi => List.mem_range.mpr (h i (by simpa using hi))
  simpa using (uniq s).length_le_of_subset sub

def fresh (s : Set) : Nodes → Set × Nodes
  | [] => (s,[])
  | x::xs =>
    if x ∈ s then fresh s xs else
      let r := fresh (s.insert x) xs
      (r.1,x::r.2)
theorem added (s : Set) (l : Nodes) :
    let r := fresh s l
    (∀ y, y ∈ r.1 ↔ y ∈ s ∨ y ∈ l) ∧
    (∀ y, y ∈ r.2 ↔ y ∉ s ∧ y ∈ l) ∧ r.1.size = s.size+r.2.length := by
  induction l generalizing s with
  | nil => simp [fresh]
  | cons x xs ih =>
    rw [fresh]
    split
    · obtain ⟨e,f,w⟩ := ih s
      simp only [e,f,List.mem_cons,w];grind
    · rename_i ne
      obtain ⟨e,f,w⟩ := ih (s.insert x)
      simp only [List.mem_cons,e,f,w,Std.HashSet.mem_insert,beq_iff_eq,
        Std.HashSet.size_insert,ne,↓reduceIte,List.length_cons]
      grind

-- All edges have constant-time generation and at most four targets.
structure Local (g : Edges) (n : Nat) : Prop where
  small : ∀ x, (g x).length ≤ 4
  inside : ∀ x y, y ∈ g x → y < n

def Pending (g : Edges) (s : Set) (f : Nodes) :=
  (∀ x ∈ f, x ∈ s) ∧ ∀ x ∈ s, x ∉ f → ∀ y ∈ g x, y ∈ s
def Closed (g : Edges) (s : Set) := ∀ x ∈ s, ∀ y ∈ g x, y ∈ s
def grow (g : Edges) (s : Set) : Nat → Nat → Prop
  | 0,y => y ∈ s
  | k+1,y => grow g s k y ∨ ∃ x, grow g s k x ∧ y ∈ g x

theorem stays {g : Edges} {s t : Set} (sub : ∀ x ∈ s, x ∈ t) (c : Closed g t)
    (k y : Nat) (h : grow g s k y) : y ∈ t := by
  induction k generalizing y with
  | zero => exact sub _ h
  | succ k ih =>
    rcases (show grow g s k y ∨ ∃ x, grow g s k x ∧ y ∈ g x from h) with e|⟨x,u,v⟩
    · exact ih _ e
    · exact c x (ih _ u) y v

theorem wave {g : Edges} {s : Set} {f : Nodes} (p : Pending g s f) :
    let r := fresh s (f.flatMap g)
    Pending g r.1 r.2 ∧ ∀ k y, grow g r.1 k y ↔ grow g s (k+1) y := by
  obtain ⟨e,u,_⟩ := added s (f.flatMap g)
  refine ⟨⟨fun x hx => (e x).mpr (.inr ((u x).mp hx).2),?_⟩,?_⟩
  · intro x hx hn y hy
    have hs : x ∈ s := by rw [e] at hx;rw [u] at hn;grind
    apply (e y).mpr
    by_cases h : x ∈ f
    · exact .inr (List.mem_flatMap.mpr ⟨x,h,hy⟩)
    · exact .inl (p.2 _ hs h _ hy)
  · intro k
    induction k with
    | zero =>
      intro y
      simp only [grow,e,List.mem_flatMap]
      constructor
      · rintro (h|⟨x,h,u⟩)
        · exact .inl h
        · exact .inr ⟨x,p.1 x h,u⟩
      · rintro (h|⟨x,h,u⟩)
        · exact .inl h
        by_cases hf : x ∈ f
        · exact .inr ⟨x,hf,u⟩
        · exact .inl (p.2 x h hf y u)
    | succ k ih =>
      intro y
      conv => lhs;rw [grow]
      conv => rhs;rw [grow]
      simp only [ih]

structure Result where
  seen : Set
  depth : Nat
  time : Nat
def flood (g : Edges) (s : Set) (f : Nodes) : Nat → Result
  | 0 => ⟨s,0,2⟩
  | fuel+1 =>
    let r := fresh s (f.flatMap g)
    let w := 90*f.length+12
    if r.2.isEmpty then ⟨s,0,w⟩ else
      let z := flood g r.1 r.2 fuel
      ⟨z.seen,z.depth+1,z.time+w⟩

structure Done (g : Edges) (s : Set) (f : Nodes) (n : Nat) (z : Result) : Prop where
  inside : Inside z.seen n
  old : ∀ x ∈ s, x ∈ z.seen
  closed : Closed g z.seen
  reached : ∀ x ∈ z.seen, grow g s z.depth x
  first : ∀ k, (∀ x ∈ z.seen, grow g s k x) → z.depth ≤ k
  cost : z.time + 102*s.size ≤ 102*z.seen.size + 90*f.length+12

theorem finish {n : Nat} (g : Edges) (loc : Local g n) (s : Set) (f : Nodes)
    (hs : Inside s n) (p : Pending g s f) (fuel : Nat) (enough : n < s.size+fuel) :
    Done g s f n (flood g s f fuel) := by
  induction fuel generalizing s f with
  | zero => have := bounded hs;omega
  | succ fuel ih =>
    let r := fresh s (f.flatMap g)
    obtain ⟨e,u,sz⟩ := added s (f.flatMap g)
    obtain ⟨pend,waveEq⟩ := wave p
    have hr : Inside r.1 n := by
      intro y hy
      rcases (e y).mp hy with h|h
      · exact hs _ h
      obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp h
      exact loc.inside x y hx
    rw [flood];simp only
    split
    · rename_i h
      have nil : r.2 = [] := List.isEmpty_iff.mp h
      refine ⟨hs,fun _ h => h,?_,fun _ h => h,fun k _ => Nat.zero_le _,by simp only;omega⟩
      intro x hx y hy
      by_cases hf : x ∈ f
      · by_cases v : y ∈ s
        · exact v
        have : y ∈ r.2 := (u y).mpr ⟨v,List.mem_flatMap.mpr ⟨x,hf,hy⟩⟩
        rw [nil] at this;contradiction
      · exact p.2 _ hx hf _ hy
    · rename_i h
      have ne : r.2 ≠ [] := by simpa [r] using h
      have pos := List.length_pos_iff.mpr ne
      change r.1.size = s.size+r.2.length at sz
      have d := ih r.1 r.2 hr pend (by omega)
      refine ⟨d.inside,fun x hx => d.old x ((e x).mpr (.inl hx)),d.closed,
        fun x hx => (waveEq _ x).mp (d.reached x hx),?_,?_⟩
      · intro k hk
        cases k with
        | zero =>
          obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
          exact False.elim (((u x).mp hx).1 (hk x (d.old _ (pend.1 x hx))))
        | succ k => exact Nat.succ_le_succ (d.first k (fun x hx => (waveEq k x).mpr (hk _ hx)))
      · have c := d.cost
        unfold r at c sz pos
        simp only;omega
end Hot100.Net
