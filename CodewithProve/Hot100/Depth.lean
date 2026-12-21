import CodewithProve.Hot100.Brackets
namespace Hot100
open Tree

/- Root-only pointer model. A program paying q dereferences can observe at
most the first q levels of payloads, including the presence bits of their
children. Giving away the whole prefix for free only strengthens it. No size
field, address arithmetic or precomputed indexes. -/
def view : Nat → Tree → Tree
  | _, nil => nil
  | 0, node _ _ _ => node 0 nil nil
  | q+1, node v l r => node v (view q l) (view q r)

def spine (t : Tree) : Nat → Tree
  | 0 => t
  | n+1 => node (Int.ofNat (n+2)) (spine t n) nil

theorem blind {n q : Nat} (h : q ≤ n) (a b : Int) (l r s t : Tree) :
    view q (spine (node a l r) n) = view q (spine (node b s t) n) := by
  induction n generalizing q with
  | zero => have : q = 0 := by omega
            simp [this,spine,view]
  | succ n ih =>
    cases q with
    | zero => rfl
    | succ q => simp [spine,view,ih (q := q) (by omega)]

theorem depth_test {n q : Nat} (f : Tree → α) (a b : Int) (l r s t : Tree)
    (h : f (view q (spine (node a l r) n)) ≠ f (view q (spine (node b s t) n))) :
    n < q := by
  apply Classical.byContradiction
  intro he
  exact h (congrArg f (blind (by omega) ..))

def leaf (a : Int) := node a nil nil

theorem spine_height (t : Tree) (n : Nat) : height (spine t n) = height t + n := by
  induction n <;> simp_all [spine,height,Nat.add_assoc]

theorem spine_diam (t : Tree) (n : Nat) :
    diameter (spine t (n+1)) = max (height t + n) (diameter t) := by
  induction n with
  | zero => simp [spine,diameter,height]
  | succ n ih =>
    rw [spine,diameter,spine_height,ih,diameter,height]
    omega

theorem spine_size (a : Tree) (i : Nat) : size (spine a i) = size a+i := by
  induction i <;> simp_all [spine,size,Nat.add_assoc]

theorem P104.lower {n q : Nat} (f : Tree → Nat)
    (ok : ∀ t, size t ≤ n+2 → f (view q t) = height t) : n < q := by
  apply depth_test (n := n) f 0 0 nil nil (leaf 1) nil
  rw [ok _ (by rw [spine_size]; simp [size]; omega),ok _ (by rw [spine_size]; simp [leaf,size]; omega),spine_height,spine_height]
  simp [leaf,height]

theorem P543.lower {n q : Nat} (f : Tree → Nat)
    (ok : ∀ t, size t ≤ n+3 → f (view q t) = diameter t) : n+1 < q := by
  apply depth_test (n := n+1) f 0 0 nil nil (leaf 1) nil
  have sz (a : Tree) (i : Nat) : size (spine a i) = size a+i := by
    induction i <;> simp_all [spine,size,Nat.add_assoc]
  rw [ok _ (by rw [sz]; simp [size]; omega),ok _ (by rw [sz]; simp [leaf,size]; omega),
    spine_diam,spine_diam]
  simp [leaf,height,diameter]; omega

theorem view_mirror (q : Nat) (t : Tree) : view q (mirror t) = mirror (view q t) := by
  induction t generalizing q with
  | nil => simp [view,mirror]
  | node v l r hl hr => cases q <;> simp [view,mirror,hl,hr]

theorem mirror_twice (t : Tree) : mirror (mirror t) = t := by
  induction t <;> simp_all [mirror]


theorem size_mirror (t : Tree) : size (mirror t) = size t := by
  induction t <;> simp_all [size,mirror,Nat.add_comm]

theorem P101.lower {n q : Nat} (f : Tree → Bool)
    (ok : ∀ t, size t = 2*n+3 → (f (view q t) = true ↔ mirror t = t)) : n+1 < q := by
  let a := spine (leaf 0) n
  let b := spine (leaf 1) n
  have ne : a ≠ b := by
    unfold a b
    clear ok
    induction n <;> simp_all [spine,leaf]
  have sa : size a = n+1 := by simp [a,spine_size,leaf,size,Nat.add_comm]
  have sb : size b = n+1 := by simp [b,spine_size,leaf,size,Nat.add_comm]
  have yes := (ok (node 0 a (mirror a)) (by rw [size,size_mirror,sa]; omega)).mpr
    (by simp [mirror,mirror_twice])
  have no := (ok (node 0 b (mirror a)) (by rw [size,size_mirror,sa,sb]; omega)).mp
  apply Classical.byContradiction
  intro h
  have e : view q (node 0 a (mirror a)) = view q (node 0 b (mirror a)) := by
    cases q with
    | zero => rfl
    | succ k =>
      have := blind (n := n) (q := k) (by omega) 0 1 nil nil nil nil
      simp [view,a,b,leaf,this]
  rw [e] at yes
  have := no yes
  simp [mirror,mirror_twice,ne] at this

theorem P226.lower (t out : Tree) {w : Nat} (ok : out = mirror t)
    (materialize : size out ≤ w) : size t ≤ w := by
  simpa [ok,size_mirror] using materialize

theorem levels_chain (v : Int) (n : Nat) :
    (levels (spine (leaf v) n)).length = n+1 ∧
    ((levels (spine (leaf v) n)).filterMap List.getLast?).length = n+1 := by
  induction n with
  | zero => simp [leaf,levels,spine,combineLevels]
  | succ n ih =>
    have e (a : List (List Int)) : combineLevels a [] = a := by cases a <;> rfl
    simp [spine,levels,e,ih.1,ih.2]

theorem P102.lower (n w : Nat) (out : List (List Int))
    (ok : out = levels (spine (leaf 0) n)) (writes : out.length ≤ w) : n+1 ≤ w := by
  rw [ok,(levels_chain ..).1] at writes; exact writes

theorem P199.lower (n w : Nat) (out : List Int)
    (ok : out = (levels (spine (leaf 0) n)).filterMap List.getLast?)
    (writes : out.length ≤ w) : n+1 ≤ w := by
  rw [ok,(levels_chain ..).2] at writes; exact writes

-- The first element is hidden behind n left edges.
theorem spine_order (a : Int) (n : Nat) :
    (inorder (spine (leaf a) n)).head? = some a ∧
    ∀ x ∈ inorder (spine (leaf a) n), x = a ∨ (2 ≤ x ∧ x ≤ (n:Int)+1) := by
  induction n with
  | zero => simp [spine,leaf,inorder]
  | succ n ih =>
    rw [spine,inorder,inorder,List.append_nil]
    constructor
    · simp [List.head?_append,ih.1]
    · intro x hx
      rcases List.mem_append.mp hx with h|h
      · have := ih.2 x h; omega
      · simp at h; omega

theorem spine_sorted (a : Int) (h : a ≤ 1) (n : Nat) :
    (inorder (spine (leaf a) n)).Pairwise (· < ·) := by
  induction n with
  | zero => simp [spine,leaf,inorder]
  | succ n ih =>
    rw [spine,inorder,inorder,List.append_nil,List.pairwise_append]
    refine ⟨ih,by simp,?_⟩
    intro x hx y hy
    simp at hy
    have := (spine_order a n).2 x hx
    omega

theorem P230.lower {n q : Nat} (f : Tree → Option Int)
    (ok : ∀ t, size t = n+1 → (inorder t).Pairwise (· < ·) →
      f (view q t) = (inorder t).head?) : n < q := by
  have e (a : Int) (h : a ≤ 1) : f (view q (spine (leaf a) n)) = some a :=
    (ok _ (by rw [spine_size]; simp [leaf,size,Nat.add_comm]) (spine_sorted a h _)).trans
      (spine_order ..).1
  apply depth_test (n := n) f 0 1 nil nil nil nil
  change f (view q (spine (leaf 0) n)) ≠ f (view q (spine (leaf 1) n))
  rw [e _ (by decide),e _ (by decide)]; decide

theorem P98.lower {n q : Nat} (f : Tree → Bool)
    (ok : ∀ t, size t = n+2 → (f (view q t) = true ↔ (inorder t).Pairwise (· < ·))) :
    n+1 < q := by
  have sz (a : Int) : size (spine (leaf a) (n+1)) = n+2 := by
    rw [spine_size]; simp [leaf,size]; omega
  have yes := (ok _ (sz 0)).mpr (spine_sorted _ (by decide) _)
  have no := (ok _ (sz 2)).mp
  have bad : ¬ (inorder (spine (leaf 2) (n+1))).Pairwise (· < ·) := by
    clear yes no ok sz
    induction n with
    | zero => simp [spine,leaf,inorder]
    | succ i ih => rw [spine,inorder,inorder,List.append_nil,List.pairwise_append]; grind
  apply Classical.byContradiction
  intro h
  have e : view q (spine (leaf 0) (n+1)) = view q (spine (leaf 2) (n+1)) :=
    blind (by omega) ..
  rw [e] at yes
  exact bad (no yes)
end Hot100
