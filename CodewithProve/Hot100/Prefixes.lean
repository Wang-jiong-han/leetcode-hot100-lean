import CodewithProve.Hot100.Breadth
namespace Hot100
open Tree

-- Constant-cost dictionary API model. The proof counts each lookup
-- and insertion. It makes no assertion about worst-case hash collisions.
abbrev Counts := Std.HashMap Int Nat
def freq (m : Counts) (k : Int) := m[k]?.getD 0
def bump (m : Counts) (k : Int) := m.insert k (freq m k+1)
theorem bumped (m : Counts) (k y : Int) :
    freq (bump m k) y = freq m y + if k = y then 1 else 0 := by
  by_cases e : k = y <;> simp [freq,bump,Std.HashMap.getElem?_insert,e]

-- trail lists all suffix sums on the path already traversed. It
-- excludes the empty suffix, which is counted separately in the map.
def nextTrail (x : Int) (trail : List Int) := x::trail.map (x+·)
def History (m : Counts) (s : Int) (trail : List Int) :=
  ∀ t, freq m (s-t) = (0::trail).count t

def startMap := bump ∅ 0
theorem history_start : History startMap 0 [] := by
  intro t
  rw [startMap,bumped,List.count_cons]
  simp [freq];grind

theorem countShift (t x : Int) (l : List Int) :
    (l.map (x+·)).count t = l.count (t-x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.count_cons,List.count_cons,ih]
    simp only [beq_iff_eq]; grind

theorem history_step {m s trail} (h : History m s trail) (x t : Int) :
    freq m (s+x-t) = (nextTrail x trail).count t ∧
    History (bump m (s+x)) (s+x) (nextTrail x trail) := by
  have e (u : Int) : freq m (s+x-u) = (nextTrail x trail).count u := by
    rw [show s+x-u = s-(u-x) by omega,h,nextTrail,List.count_cons,List.count_cons,countShift]
    simp only [beq_iff_eq]; grind
  refine ⟨e t,?_⟩
  intro u
  rw [bumped,e,List.count_cons]
  simp only [beq_iff_eq];grind

namespace P560
-- Every nonempty subarray occurs once, grouped by its right endpoint.
def segments (trail : List Int) : List Int → List Int
  | [] => []
  | x::xs => nextTrail x trail ++ segments (nextTrail x trail) xs

def countFrom (t : Int) (m : Counts) (s ans : Int) : List Int → Int × Nat
  | [] => (ans,2)
  | x::xs =>
    let v := s+x
    let a := ans + Int.ofNat (freq m (v-t))
    let r := countFrom t (bump m v) v a xs
    (r.1,r.2+12)

theorem count_ok (t : Int) (m : Counts) (s ans : Int) (xs trail : List Int)
    (inv : History m s trail) :
    countFrom t m s ans xs =
      (ans + Int.ofNat ((segments trail xs).count t),12*xs.length+2) := by
  induction xs generalizing s m ans trail with
  | nil => simp [segments,countFrom]
  | cons x xs ih =>
    obtain ⟨e,h⟩ := history_step inv x t
    rw [countFrom,ih _ _ _ _ h,segments,List.count_append,e]
    simp [Int.add_assoc]; omega

def fast (a : List Int) (t : Int) :=
  let r := countFrom t startMap 0 0 a
  (r.1,r.2+4)
theorem verified (a : List Int) (t : Int) :
    fast a t = (Int.ofNat ((segments [] a).count t),12*a.length+6) := by
  simp [fast,count_ok _ _ _ _ _ _ history_start]
#guard (fast [1,-1,0] 0).1 == 3
end P560

namespace P437
-- The dictionary is scoped to the current path, so sibling subtrees
-- never see each other's prefix sums.
def countFrom (t : Int) (m : Counts) (s : Int) : Tree → Nat × Nat
  | nil => (0,2)
  | node x l r =>
    let v := s+x
    let now := freq m (v-t)
    let child := bump m v
    let left := countFrom t child v l
    let right := countFrom t child v r
    (now+left.1+right.1,16+left.2+right.2)

def cross (u : Tree) (trail : List Int) (t : Int) :=
  (trail.map fun b => (down u).count (t-b)).sum

theorem cross_shift (x t : Int) (l r : Tree) (trail : List Int) :
    (nextTrail x trail).count t +
      cross l (nextTrail x trail) t + cross r (nextTrail x trail) t =
    (down (node x l r)).count t + cross (node x l r) trail t := by
  induction trail with
  | nil =>
    simp [nextTrail,cross,down,List.count_cons,countShift,List.count_append]
    omega
  | cons a trail ih =>
    simp only [nextTrail,cross,down,List.map_cons,List.count_cons,
      countShift,List.count_append,List.sum_cons] at ih ⊢
    rw [show t-(x+a) = t-a-x by omega]
    simp only [beq_iff_eq] at *
    split <;> split <;> split <;> omega

theorem count_ok (t : Int) (m : Counts) (s : Int) (u : Tree) (trail : List Int)
    (inv : History m s trail) :
    countFrom t m s u =
      ((downward u).count t + cross u trail t,18*size u+2) := by
  induction u generalizing m s trail with
  | nil =>
    have h (l : List Int) : cross nil l t = 0 := by
      induction l <;> simp_all [cross,down]
    simp [countFrom,downward,h,size]
  | node x l r il ir =>
    have ⟨e,h⟩ := history_step inv x t
    rw [countFrom,il _ _ _ h,ir _ _ _ h,e,downward,List.count_append,List.count_append,size]
    have := cross_shift x t l r trail
    simp only [Prod.mk.injEq]; omega

def fast (u : Tree) (t : Int) :=
  let a := countFrom t startMap 0 u
  (a.1,a.2+4)
theorem verified (u : Tree) (t : Int) :
    fast u t = ((downward u).count t,18*size u+6) := by
  simp [fast,count_ok _ _ _ _ _ history_start,cross]

#guard (fast sample 3).1 == 2
#guard (fast (node 0 (leaf 0) (leaf 0)) 0).1 == 5
end P437
end Hot100
