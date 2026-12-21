import CodewithProve.Hot100.Depth
namespace Hot100
open Tree

theorem skip_ancestors (t : Tree) (n : Nat) :
    P236.solve 0 (-1) (spine t n) = P236.solve 0 (-1) t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [spine,P236.solve,ih,P236.solve]
    have a : (Int.ofNat (n+2) == 0) = false := by simp; omega
    have b : (Int.ofNat (n+2) == -1) = false := by simp; omega
    cases P236.solve 0 (-1) t <;> simp only [a,b,Bool.false_or,Bool.false_eq_true,↓reduceIte]

-- Nodes 0 and -1 are fixed. In one tree they are siblings, in the
-- other 0 is an ancestor. Both have the same total number of nodes.
theorem P236.lower {q n : Nat} (f : Tree → Option Int)
    (ok : ∀ t, size t = n+3 → 0 ∈ inorder t → -1 ∈ inorder t → (inorder t).Nodup →
       f (view q t) = solve 0 (-1) t) : n < q := by
  let a := node 1 (leaf 0) (leaf (-1))
  let b := node 1 (node 0 (leaf (-1)) nil) nil
  have valid (t : Tree) (h : t = a ∨ t = b) (k : Nat) :
      0 ∈ inorder (spine t k) ∧ -1 ∈ inorder (spine t k) ∧
      (inorder (spine t k)).Nodup ∧ ∀ x ∈ inorder (spine t k), x ≤ (k:Int)+1 := by
    induction k with
    | zero => rcases h with rfl|rfl <;> simp [spine,a,b,leaf,inorder]
    | succ k ih =>
      obtain ⟨v,w,d,u⟩ := ih
      rw [spine,inorder,inorder,List.append_nil]
      simp [v,w,d,List.nodup_append]
      grind
  have eq (t : Tree) (h : t = a ∨ t = b) :
      f (view q (spine t n)) = solve 0 (-1) t := by
    obtain ⟨v,w,d,_⟩ := valid t h n
    rw [ok _ (by rw [spine_size]; rcases h with rfl|rfl <;> simp [a,b,leaf,size]; all_goals omega) v w d,
      skip_ancestors]
  apply Classical.byContradiction
  intro e
  have he : view q (spine a n) = view q (spine b n) := blind (by omega) ..
  have := eq a (.inl rfl)
  rw [he,eq b (.inr rfl)] at this
  exact (by decide : solve 0 (-1) (node 1 (node 0 (leaf (-1)) nil) nil) ≠ solve 0 (-1) (node 1 (leaf 0) (leaf (-1)))) this

-- No positive root labels can introduce a zero sum above the leaf.
theorem path_nonneg (a : Int) (ha : 0 ≤ a) (n : Nat) :
    ∀ x ∈ down (spine (leaf a) n), 0 ≤ x := by
  induction n with
  | zero => simp [spine,leaf,down,ha]
  | succ n ih =>
    simp [spine,down]
    grind

theorem downward_zero (a : Int) (ha : 0 ≤ a) (n : Nat) :
    (downward (spine (leaf a) n)).count 0 = if a = 0 then 1 else 0 := by
  induction n with
  | zero => simp [spine,leaf,downward,down,List.count_cons]
  | succ n ih =>
    have h : 0 ∉ down (spine (leaf a) (n+1)) := by
      rw [spine,down]
      simp [down]
      have := path_nonneg a ha n
      grind
    have e := List.count_eq_zero_of_not_mem h
    rw [spine] at e
    rw [spine,downward,List.count_append,List.count_append,e,ih,downward]
    simp

theorem P437.lower {q n : Nat} (f : Tree → Nat)
    (ok : ∀ t, size t = n+1 → f (view q t) = (downward t).count 0) : n < q := by
  have e (a : Int) (ha : 0 ≤ a) : f (view q (spine (leaf a) n)) =
      if a = 0 then 1 else 0 := by
    rw [ok _ (by rw [spine_size]; simp [size,leaf,Nat.add_comm]),downward_zero a ha]
  apply depth_test (n := n) f 0 1 nil nil nil nil
  change f (view q (spine (leaf 0) n)) ≠ f (view q (spine (leaf 1) n))
  rw [e _ (by decide),e _ (by decide)]; decide

-- With all labels nonpositive the maximum path sum is the largest
-- label. Equality to zero distinguishes the deepest leaf.
def negativeChain (a : Int) : Nat → Tree
  | 0 => leaf a
  | n+1 => node (-1) (negativeChain a n) nil

theorem negativeFacts (a : Int) (h : a ≤ 0) (n : Nat) :
    size (negativeChain a n) = n+1 ∧ (∀ x ∈ down (negativeChain a n), x ≤ 0) ∧
    (0 ∈ allPaths (negativeChain a n) ↔ a = 0) := by
  induction n with
  | zero => simp [negativeChain,leaf,size,down,allPaths,through,h,eq_comm]
  | succ n ih =>
    obtain ⟨sz,hx,hz⟩ := ih
    simp [negativeChain,size,sz,down,allPaths,through,hz]
    grind

theorem nonpositive (a : Int) (h : a ≤ 0) (n : Nat) :
    ∀ y ∈ allPaths (negativeChain a n), y ≤ 0 := by
  induction n with
  | zero => simp [negativeChain,leaf,allPaths,down,through,h]
  | succ n ih =>
    have := (negativeFacts a h n).2.1
    simp [negativeChain,allPaths,through,down]
    grind

theorem P124.lower {q n : Nat} (f : Tree → Bool)
    (ok : ∀ t, size t = n+1 → (∀ y ∈ allPaths t, y ≤ 0) → (f (view q t) = true ↔ 0 ∈ allPaths t)) : n < q := by
  apply Classical.byContradiction
  intro h
  have e : view q (negativeChain 0 n) = view q (negativeChain (-1) n) := by
    clear ok
    induction n generalizing q with
    | zero => have : q = 0 := by omega
              rw [this]; rfl
    | succ n ih =>
      cases q with
      | zero => rfl
      | succ q => simp [negativeChain,view,ih (q := q) (by omega)]
  obtain ⟨s,_,a⟩ := negativeFacts 0 (by decide) n
  obtain ⟨t,_,b⟩ := negativeFacts (-1) (by decide) n
  have yes := (ok _ s (nonpositive _ (by decide) _)).mpr (a.mpr rfl)
  rw [e] at yes
  exact (by decide : (-1:Int) ≠ 0) (b.mp ((ok _ t (nonpositive _ (by decide) _)).mp yes))

-- Sequential pointer reads. Each cell yields its identity and successor.
theorem suffix_hidden {n q : Nat} {xs : List α} (h : xs.length = n) (hq : q ≤ n)
    (x y : α) : (xs++[x]).take q = (xs++[y]).take q := by
  rw [List.take_append_of_le_length (by omega),List.take_append_of_le_length (l₂ := [y]) (by omega)]

theorem P234.lower {q n : Nat} (f : List Nat → Bool)
    (ok : ∀ a : List Nat, a.length = n+2 → (f (a.take q) = true ↔ a.reverse = a)) : n+1 < q := by
  let a := List.replicate (n+1) 0
  apply Classical.byContradiction
  intro h
  have e := suffix_hidden (xs := a) (n := n+1) (q := q) (by simp [a]) (by omega) 0 1
  have y := (ok (a++[0]) (by simp [a])).mpr (by
    simp [a,← List.replicate_succ',List.replicate_succ])
  rw [e] at y
  have bad := (ok (a++[1]) (by simp [a])).mp y
  have := congrArg List.head? bad
  simp [a,List.replicate_succ] at this

-- Last edge of a chain with nodes 0,...,n. The prefix up to that edge
-- is 1,...,n. Null terminates; a back-edge goes to the indicated entry.
def chainEdges (n : Nat) := (List.range n).map fun i => some (i+1)

theorem P141.lower {q n : Nat} (f : List (Option Nat) → Bool)
    (ok : ∀ e : Option Nat, (∀ i, e = some i → i ≤ n) →
      f ((chainEdges n ++ [e]).take q) = e.isSome) : n < q := by
  apply Classical.byContradiction
  intro h
  have e := suffix_hidden (xs := chainEdges n) (n := n) (q := q) (by simp [chainEdges])
    (by omega) none (some 0)
  have := ok none (by simp)
  rw [e,ok (some 0) (by simp)] at this
  contradiction

theorem P142.lower {q n : Nat} (f : List (Option Nat) → Option Nat)
    (ok : ∀ e : Option Nat, (∀ i, e = some i → i ≤ n) →
      f ((chainEdges n ++ [e]).take q) = e) : n < q := by
  apply P141.lower (fun l => (f l).isSome)
  intro e he
  rw [ok e he]

-- B is the single node n+1. A either terminates or joins B at its last edge.
theorem P160.lower {q n : Nat} (f : List (Option Nat) → Option Nat)
    (ok : ∀ e : Option Nat, (e = none ∨ e = some (n+1)) →
      f ((chainEdges n ++ [e]).take q) = e) : n < q := by
  apply Classical.byContradiction
  intro h
  have e := suffix_hidden (xs := chainEdges n) (n := n) (q := q) (by simp [chainEdges])
    (by omega) none (some (n+1))
  have := ok none (.inl rfl)
  rw [e,ok _ (.inr rfl)] at this
  contradiction
end Hot100
