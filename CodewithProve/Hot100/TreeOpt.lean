import CodewithProve.Hot100.Prefixes

namespace Hot100
open Tree
namespace P124
-- A nonnegative downward gain is allowed to stop before the child.
-- The global optimum must include at least one node.
structure Stats where
  gain : Int
  best : Option Int
  time : Nat

def fast : Tree → Stats
  | nil => ⟨0,none,2⟩
  | node v l r =>
    let a := fast l
    let b := fast r
    let peak := a.gain + v + b.gain
    ⟨max 0 (v+max a.gain b.gain),
      some (max peak (max (a.best.getD peak) (b.best.getD peak))),
      a.time+b.time+18⟩

def dominates (x : Int) (l : List Int) := x ∈ l ∧ ∀ y ∈ l, y ≤ x

theorem gain_ok (t : Tree) : dominates (fast t).gain (0::down t) := by
  induction t with
  | nil => simp [dominates,fast,down]
  | node v l r il ir =>
    obtain ⟨al,hl⟩ := il
    obtain ⟨ar,hr⟩ := ir
    let a := (fast l).gain
    let b := (fast r).gain
    change dominates (max 0 (v+max a b)) (0::v::(down l ++ down r).map (v+·))
    constructor
    · have e : max a b ∈ 0::(down l ++ down r) := by
        by_cases h : a ≤ b
        · rw [Int.max_eq_right h]; simp at ar; simp [b]; grind
        · rw [Int.max_eq_left (by omega)]; simp at al; simp [a]; grind
      by_cases h : v + max a b ≤ 0
      · rw [Int.max_eq_left h]; simp
      · rw [Int.max_eq_right (by omega)]
        rcases List.mem_cons.mp e with e|e
        · simp [e]
        · exact .tail _ (.tail _ (List.mem_map.mpr ⟨_,e,rfl⟩))
    · intro y hy
      have h0 : 0 ≤ a := hl _ (by simp)
      rcases List.mem_cons.mp hy with rfl|hy
      · omega
      rcases List.mem_cons.mp hy with rfl|hy
      · omega
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      rcases List.mem_append.mp hx with h|h
      · have : x ≤ a := hl _ (by simp [h]); omega
      · have : x ≤ b := hr _ (by simp [h]); omega

theorem peak_ok (v : Int) (l r : Tree) :
    dominates ((fast l).gain+v+(fast r).gain) (through v (down l) (down r)) := by
  obtain ⟨al,hl⟩ := gain_ok l
  obtain ⟨ar,hr⟩ := gain_ok r
  constructor
  · exact List.mem_flatMap.mpr ⟨_,al,List.mem_map.mpr ⟨_,ar,rfl⟩⟩
  · intro y hy
    obtain ⟨a,ha,e⟩ := List.mem_flatMap.mp hy
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp e
    have := hl a ha
    have := hr b hb
    omega

theorem padded (p : Int) (l : List Int) : dominates (max p (l.max?.getD p)) (p::l) := by
  cases e : l.max? with
  | none =>
    have := List.max?_eq_none_iff.mp e
    simp [dominates,this]
  | some z =>
    obtain ⟨hm,hu⟩ := List.max?_eq_some_iff.mp e
    simp only [Option.getD_some]
    constructor
    · by_cases h : p ≤ z
      · simp [Int.max_eq_right h,hm]
      · simp [Int.max_eq_left (show z ≤ p by omega)]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · omega
      · have := hu y hy;omega

theorem verified (t : Tree) :
    (fast t).best = (allPaths t).max? ∧ (fast t).time = 20*size t+2 := by
  induction t with
  | nil => simp [fast,allPaths,size]
  | node v l r il ir =>
    let p := (fast l).gain + v + (fast r).gain
    let a := (allPaths l).max?.getD p
    let b := (allPaths r).max?.getD p
    obtain ⟨hp,up⟩ := peak_ok v l r
    have ⟨hl,ul⟩ := padded p (allPaths l)
    have ⟨hr,ur⟩ := padded p (allPaths r)
    rw [fast,allPaths,size]
    simp only [il.1,ir.1,il.2,ir.2]
    refine ⟨Eq.symm (List.max?_eq_some_iff.mpr ?_),by omega⟩
    change dominates (max p (max a b)) (through v (down l) (down r) ++ allPaths l ++ allPaths r)
    change max p a ∈ _ at hl
    change max p b ∈ _ at hr
    change p ∈ _ at hp
    change ∀ y ∈ _, y ≤ p at up
    change ∀ y ∈ _, y ≤ max p a at ul
    change ∀ y ∈ _, y ≤ max p b at ur
    simp only [dominates,List.mem_cons,List.mem_append] at *
    constructor
    · by_cases h : a ≤ b
      · rw [Int.max_eq_right h]; grind
      · rw [Int.max_eq_left (show b ≤ a by omega)]; grind
    · intro y h
      rcases h with (h|h)|h
      · have := up _ h; omega
      · have := ul _ (.inr h); omega
      · have := ur _ (.inr h); omega
#guard (fast sample).best == some 6
#guard (fast (leaf (-8))).best == some (-8)
end P124

namespace P230
-- Continuation-free version of the early-exit inorder search.
-- The index is zero-based here. Absence exhausts the whole subtree.
def seek : Tree → Nat → Option Int × Nat × Nat
  | nil,k => (none,k,2)
  | node v l r,k =>
    let x := seek l k
    if x.1.isSome then (x.1,0,x.2.2+6)
    else if x.2.1 = 0 then (some v,0,x.2.2+8)
    else let y := seek r (x.2.1-1)
         (y.1,y.2.1,x.2.2+y.2.2+10)

theorem exhaustive (t : Tree) (k : Nat) (h : size t ≤ k) :
    seek t k = (none,k-size t,12*size t+2) := by
  induction t generalizing k with
  | nil => simp [seek,size]
  | node v l r il ir =>
    rw [size] at h
    rw [seek,il _ (by omega)]
    simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]
    rw [ite_eq_right (by omega),ir _ (by omega),size]
    simp only [Prod.mk.injEq]; grind

theorem early (t : Tree) (k : Nat) (h : k < size t) :
    (seek t k).1 = (inorder t)[k]? ∧
    (seek t k).2.2 ≤ 12*k + 12*height t := by
  induction t generalizing k with
  | nil => simp [size] at h
  | node v l r il ir =>
    rw [size] at h
    rw [seek,inorder,List.append_assoc,List.singleton_append,height]
    by_cases hl : k < size l
    · obtain ⟨e,b⟩ := il k hl
      have hlt : k < (inorder l).length := by rwa [inorder_size]
      have hs : (seek l k).1.isSome = true := by simp [e,hlt]
      rw [ite_eq_left hs,List.getElem?_append_left hlt]
      exact ⟨e,by simp only;omega⟩
    · rw [exhaustive _ _ (by omega),List.getElem?_append_right (by rw [inorder_size]; omega),
        inorder_size]
      simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]
      split
      · rename_i eq
        rw [eq]
        simp; omega
      · have ⟨e,b⟩ := ir (k-size l-1) (by omega)
        obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show k-size l ≠ 0 by omega)
        rw [hm] at e b ⊢
        simp only [Nat.succ_sub_one,List.getElem?_cons_succ] at e b ⊢
        exact ⟨e,by omega⟩

theorem early_verified (t : Tree) (k : Nat) (h : StrictBST t) (hk : 1 ≤ k) (hs : k ≤ size t) :
    (inorder t).Pairwise (· < ·) ∧ (seek t (k-1)).1 = (inorder t)[k-1]? ∧
    (seek t (k-1)).2.2 ≤ 12*(k-1)+12*height t :=
  ⟨(sorted_iff t).mpr h,early t (k-1) (by omega)⟩
#guard (seek sample 0).1 == some 1
end P230
end Hot100
