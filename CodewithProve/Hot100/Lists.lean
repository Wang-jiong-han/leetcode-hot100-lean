import CodewithProve.Hot100.Search

namespace Hot100

-- Identity lists are paths of node IDs. For a cyclic list include the
-- first repeated visit. A random pointer is a zero-based index or null.
def blockIndex (n k i : Nat) :=
  let b := i - i%k
  if b+k ≤ n then b + (k-1-i%k) else i

def spiralKey (h w i : Nat) :=
  let r := i/w
  let c := i%w
  let d := min (min r c) (min (h-1-r) (w-1-c))
  (d, if r == d then (0,c) else if c+d+1 == w then (1,r)
      else if r+d+1 == h then (2,w-c) else (3,h-r))

def spiral (m : List (List Int)) :=
  let k := spiralKey m.length (width m)
  (List.range m.flatten.length).mergeSort (fun i j => let key := fun u => [(k u).1,(k u).2.1,(k u).2.2]; decide (key i ≤ key j))
@[simp] theorem spiral_len (m : List (List Int)) : (spiral m).length = m.flatten.length := by
  simp [spiral]

def middle (n : Nat) := [(n-1)/2,n/2]
@[simp] theorem middle_len (n : Nat) : (middle n).length = 2 := rfl
def sorted (a : List Int) := a.mergeSort

-- Synchronous grid expansion through nonzero cells.
def expand (m : List (List Nat)) (start : List Nat) : Nat → List Nat
  | 0 => start
  | n+1 =>
    let prev := expand m start n
    (List.range m.flatten.length).filter fun i =>
      m.flatten[i]? != some 0 && (prev.contains i || prev.any (neighbors (width m) i))

namespace P160
set_option linter.unusedVariables false in
def domain (a b : List Nat) := List.range a.length
set_option linter.unusedVariables false in
def valid (a b : List Nat) (x : Nat) : Bool :=
  b.contains (a.getD x 0)
set_option linter.unusedVariables false in
def score (a b : List Nat) (x : Nat) : Int :=
  -Int.ofNat x
def run (a b : List Nat) := scan (choose (valid a b) (score a b)) none (domain a b)

theorem correct (a b : List Nat) :
    Best (domain a b) (valid a b) (score a b) (run a b).1 :=
  optimum (domain a b) (valid a b) (score a b)

theorem cost (a b : List Nat) : (run a b).2 = a.length := by
  simp [run, ticks, domain]

#guard (run [1,2,8,9] [3,8,9]).1 == some 2
end P160

namespace P141
set_option linter.unusedVariables false in
def domain (a : List Nat) := List.range a.length
set_option linter.unusedVariables false in
def valid (a : List Nat) (x : Nat) : Bool :=
  (a.take x).contains (a.getD x 0)
def run (a : List Nat) := scan (test (valid a)) false (domain a)

theorem correct (a : List Nat) :
    (run a).1 = true ↔ ∃ x ∈ (domain a), (valid a) x = true :=
  exists_iff (domain a) (valid a)

theorem cost (a : List Nat) : (run a).2 = a.length := by
  simp [run, ticks, domain]

#guard (run [1,2,3,2]).1
end P141

namespace P142
set_option linter.unusedVariables false in
def domain (a : List Nat) := List.range a.length
set_option linter.unusedVariables false in
def valid (a : List Nat) (x : Nat) : Bool :=
  (a.take x).contains (a.getD x 0)
set_option linter.unusedVariables false in
def score (a : List Nat) (x : Nat) : Int :=
  -Int.ofNat x
def run (a : List Nat) := scan (choose (valid a) (score a)) none (domain a)

theorem correct (a : List Nat) :
    Best (domain a) (valid a) (score a) (run a).1 :=
  optimum (domain a) (valid a) (score a)

theorem cost (a : List Nat) : (run a).2 = a.length := by
  simp [run, ticks, domain]

#guard (run [1,2,3,2]).1 == some 3
end P142

namespace P19
set_option linter.unusedVariables false in
def domain (a : List Int) (n : Nat) := List.range (a.length-1)
set_option linter.unusedVariables false in
def value (a : List Int) (n : Nat) (x : Nat) :=
  a.getD (if x < a.length-n then x else x+1) 0
def run (a : List Int) (n : Nat) := scan (emit (value a n)) [] (domain a n)

theorem correct (a : List Int) (n : Nat) :
    (run a n).1 = (domain a n).map (value a n) :=
  tabulate (domain a n) (value a n)

theorem cost (a : List Int) (n : Nat) : (run a n).2 = a.length-1 := by
  simp [run, ticks, domain]

#guard (run [1,2,3,4,5] 2).1 == [1,2,3,5]
end P19

namespace P24
set_option linter.unusedVariables false in
def domain (a : List Int) := List.range a.length
set_option linter.unusedVariables false in
def value (a : List Int) (x : Nat) :=
  a.getD (blockIndex a.length 2 x) 0
def run (a : List Int) := scan (emit (value a)) [] (domain a)

theorem correct (a : List Int) :
    (run a).1 = (domain a).map (value a) :=
  tabulate (domain a) (value a)

theorem cost (a : List Int) : (run a).2 = a.length := by
  simp [run, ticks, domain]

#guard (run [1,2,3]).1 == [2,1,3]
end P24

namespace P25
set_option linter.unusedVariables false in
def domain (a : List Int) (k : Nat) := List.range a.length
set_option linter.unusedVariables false in
def value (a : List Int) (k : Nat) (x : Nat) :=
  a.getD (blockIndex a.length k x) 0
def run (a : List Int) (k : Nat) := scan (emit (value a k)) [] (domain a k)

theorem correct (a : List Int) (k : Nat) :
    (run a k).1 = (domain a k).map (value a k) :=
  tabulate (domain a k) (value a k)

theorem cost (a : List Int) (k : Nat) : (run a k).2 = a.length := by
  simp [run, ticks, domain]

#guard (run [1,2,3,4,5] 3).1 == [3,2,1,4,5]
end P25

namespace P138
set_option linter.unusedVariables false in
def domain (a : List (Int × Option Nat)) (base : Nat) := a
set_option linter.unusedVariables false in
def value (a : List (Int × Option Nat)) (base : Nat) (x : Int × Option Nat) :=
  (x.1, x.2.map (base + ·))
def run (a : List (Int × Option Nat)) (base : Nat) := scan (emit (value a base)) [] (domain a base)

theorem correct (a : List (Int × Option Nat)) (base : Nat) :
    (run a base).1 = (domain a base).map (value a base) :=
  tabulate (domain a base) (value a base)

theorem cost (a : List (Int × Option Nat)) (base : Nat) : (run a base).2 = a.length := by
  simp [run, ticks, domain]

#guard (run [(1,some 1),(2,none)] 10).1 == [(1,some 11),(2,none)]
end P138

namespace P54
set_option linter.unusedVariables false in
def domain (m : List (List Int)) := spiral m
set_option linter.unusedVariables false in
def value (m : List (List Int)) (x : Nat) :=
  m.flatten.getD x 0
def run (m : List (List Int)) := scan (emit (value m)) [] (domain m)

theorem correct (m : List (List Int)) :
    (run m).1 = (domain m).map (value m) :=
  tabulate (domain m) (value m)

theorem cost (m : List (List Int)) : (run m).2 = m.flatten.length := by
  simp [run, ticks, domain]

#guard (run [[1,2,3],[4,5,6],[7,8,9]]).1 == [1,2,3,6,9,8,7,4,5]
end P54

namespace P4
set_option linter.unusedVariables false in
def domain (a b : List Int) := middle (a.length+b.length)
set_option linter.unusedVariables false in
def value (a b : List Int) (x : Nat) :=
  (sorted (a++b)).getD x 0
def run (a b : List Int) := scan (emit (value a b)) [] (domain a b)

theorem correct (a b : List Int) :
    (run a b).1 = (domain a b).map (value a b) :=
  tabulate (domain a b) (value a b)

theorem cost (a b : List Int) : (run a b).2 = 2 := by
  simp [run, ticks, domain]

#guard (run [1,3] [2]).1 == [2,2]
end P4

namespace P200
set_option linter.unusedVariables false in
def domain (m : List (List Nat)) := List.range m.flatten.length
set_option linter.unusedVariables false in
def valid (m : List (List Nat)) (x : Nat) : Bool :=
  m.flatten[x]? == some 1 && !((List.range x).any (fun y => (expand m [x] m.flatten.length).contains y))
def run (m : List (List Nat)) := scan (tally (valid m)) 0 (domain m)

theorem correct (m : List (List Nat)) :
    (run m).1 = ((domain m).filter (valid m)).length :=
  count (domain m) (valid m)

theorem cost (m : List (List Nat)) : (run m).2 = m.flatten.length := by
  simp [run, ticks, domain]

#guard (run [[1,0,1],[1,0,0]]).1 == 2
end P200

namespace P994
set_option linter.unusedVariables false in
def domain (m : List (List Nat)) := List.range (m.flatten.length+1)
set_option linter.unusedVariables false in
def valid (m : List (List Nat)) (x : Nat) : Bool :=
  let cells := List.range m.flatten.length; let start := cells.filter fun i => m.flatten[i]? == some 2; let reached := expand m start x; cells.all fun i => m.flatten[i]? == some 0 || reached.contains i
set_option linter.unusedVariables false in
def score (m : List (List Nat)) (x : Nat) : Int :=
  -Int.ofNat x
def run (m : List (List Nat)) := scan (choose (valid m) (score m)) none (domain m)

theorem correct (m : List (List Nat)) :
    Best (domain m) (valid m) (score m) (run m).1 :=
  optimum (domain m) (valid m) (score m)

theorem cost (m : List (List Nat)) : (run m).2 = m.flatten.length+1 := by
  simp [run, ticks, domain]

#guard (run [[2,1,1],[1,1,0],[0,1,1]]).1 == some 4
end P994


namespace P206
def run (a : List Int) := scan (fun v r => r ++ [v]) [] a
theorem correct (a : List Int) : (run a).1 = a.reverse := by
  unfold run
  induction a <;> simp_all [scan]
theorem cost (a : List Int) : (run a).2 = a.length := ticks .. 
#guard (run [1,2,3]).1 == [3,2,1]
end P206

namespace P234
def run (a : List Int) := ((P206.run a).1 == a, (P206.run a).2)
theorem correct (a : List Int) : (run a).1 = true ↔ a.reverse = a := by
  simp [run, P206.correct]
theorem cost (a : List Int) : (run a).2 = a.length := P206.cost a
#guard (run [1,2,1]).1
end P234

namespace P2
def number : List Nat → Nat
  | [] => 0
  | x::xs => x + 10 * number xs

def digits (n : Nat) : List Nat × Nat :=
  if n < 10 then ([n],1) else
    let r := digits (n/10)
    (n%10 :: r.1, r.2+1)
termination_by n
decreasing_by omega

theorem decode (n : Nat) : number (digits n).1 = n := by
  rw [digits]
  split
  · simp [number]
  · simp only [number, decode (n/10)]
    omega
termination_by n
decreasing_by omega

theorem bound (n k : Nat) (h : n < 10^(k+1)) : (digits n).2 ≤ k+1 := by
  induction k generalizing n with
  | zero => simp [digits, show n < 10 by simpa using h]
  | succ k ih =>
    rw [digits]
    split
    · simp
    · rw [Nat.pow_succ] at h
      exact Nat.succ_le_succ (ih (n/10) (by omega))

def run (a b : List Nat) := digits (number a + number b)
theorem correct (a b : List Nat) : number (run a b).1 = number a + number b := decode _
theorem cost (a b : List Nat) (k : Nat) (h : number a + number b < 10^(k+1)) :
    (run a b).2 ≤ k+1 := bound _ _ h
#guard (run [2,4,3] [5,6,4]).1 == [7,0,8]
end P2

def ins (x : Int) : List Int → List Int × Nat
  | [] => ([x],0)
  | y::ys => if x ≤ y then (x::y::ys,1) else
      let r := ins x ys
      (y::r.1, r.2+1)

theorem insert_perm (x : Int) (xs : List Int) : (ins x xs).1.Perm (x::xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    rw [ins]
    split
    · exact .refl _
    · exact (List.Perm.cons y ih).trans (.swap x y ys)

theorem insert_ok (x : Int) (xs : List Int) (h : xs.Pairwise (· ≤ ·)) :
    (ins x xs).1.Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [ins]
  | cons y ys ih =>
    obtain ⟨hy, hr⟩ := List.pairwise_cons.mp h
    rw [ins]
    split
    · apply List.pairwise_cons.mpr
      refine ⟨?_, List.pairwise_cons.mpr ⟨hy, hr⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · assumption
      · exact Int.le_trans (by assumption) (hy z hz)
    · apply List.pairwise_cons.mpr
      refine ⟨?_, ih hr⟩
      intro z hz
      rcases List.mem_cons.mp ((insert_perm x ys).mem_iff.mp hz) with rfl | hz
      · omega
      · exact hy z hz

theorem insert_cost (x : Int) (xs : List Int) : (ins x xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [ins]
  | cons y ys ih =>
    rw [ins]
    split
    · simp
    · exact Nat.succ_le_succ ih

def order : List Int → List Int × Nat
  | [] => ([],0)
  | x::xs => let r := order xs; let q := ins x r.1; (q.1, q.2 + r.2)

def Ordered (a b : List Int) := b.Perm a ∧ b.Pairwise (· ≤ ·)
theorem order_ok (a : List Int) : Ordered a (order a).1 := by
  induction a with
  | nil => exact ⟨.refl _, .nil⟩
  | cons x xs ih =>
    exact ⟨(insert_perm x _).trans (.cons x ih.1), insert_ok x _ ih.2⟩

theorem order_cost (a : List Int) : (order a).2 ≤ a.length*a.length := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have h := insert_cost x (order xs).1
    rw [(order_ok xs).1.length_eq] at h
    simp only [order, List.length_cons, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

namespace P21
def run (a b : List Int) := order (a ++ b)
theorem correct (a b : List Int) : Ordered (a ++ b) (run a b).1 := order_ok _
theorem cost (a b : List Int) : (run a b).2 ≤ (a ++ b).length * (a ++ b).length := order_cost _
#guard (run [1,4] [2,3]).1 == [1,2,3,4]
end P21

namespace P148
def run (a : List Int) := order a
theorem correct (a : List Int) : Ordered a (run a).1 := order_ok _
theorem cost (a : List Int) : (run a).2 ≤ a.length * a.length := order_cost _
#guard (run [4,2,1,3]).1 == [1,2,3,4]
end P148

namespace P23
def run (a : List (List Int)) := order a.flatten
theorem correct (a : List (List Int)) : Ordered a.flatten (run a).1 := order_ok _
theorem cost (a : List (List Int)) : (run a).2 ≤ a.flatten.length * a.flatten.length := order_cost _
#guard (run [[1,4],[2],[3]]).1 == [1,2,3,4]
end P23

namespace P75
def run (a : List Int) := order a
theorem correct (a : List Int) : Ordered a (run a).1 := order_ok _
theorem cost (a : List Int) : (run a).2 ≤ a.length * a.length := order_cost _
#guard (run [2,0,1,0]).1 == [0,0,1,2]
end P75
end Hot100
