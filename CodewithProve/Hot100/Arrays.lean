import CodewithProve.Hot100.Core

namespace Hot100


-- A segment (start, lenMinusOne) is nonempty. Use fits before slicing.
def fits (a : List α) (x : Nat × Nat) := decide (x.1 + x.2 < a.length)
def slice (a : List α) (x : Nat × Nat) := (a.drop x.1).take (x.2+1)
def canon (s : List Char) := s.mergeSort
def peak (a : List Nat) := a.foldl max 0
def prod (a : List Int) := a.foldl (· * ·) 1


namespace P1
set_option linter.unusedVariables false in
def domain (a : List Int) (t : Int) := pairs a.length
set_option linter.unusedVariables false in
def valid (a : List Int) (t : Int) (x : Nat × Nat) : Bool :=
  decide (x.1 < x.2 ∧ a.getD x.1 0 + a.getD x.2 0 = t)
set_option linter.unusedVariables false in
def score (a : List Int) (t : Int) (x : Nat × Nat) : Int :=
  0
def run (a : List Int) (t : Int) := scan (choose (valid a t) (score a t)) none (domain a t)

theorem correct (a : List Int) (t : Int) :
    Best (domain a t) (valid a t) (score a t) (run a t).1 :=
  optimum (domain a t) (valid a t) (score a t)

theorem cost (a : List Int) (t : Int) : (run a t).2 = a.length*a.length := by
  simp [run, ticks, domain]

#guard (run [3,3] 6).1 == some (0,1)
end P1

namespace P49
set_option linter.unusedVariables false in
def domain (ss : List (List Char)) := (ss.map canon).eraseDups
set_option linter.unusedVariables false in
def value (ss : List (List Char)) (x : List Char) :=
  ss.filter fun s => canon s == x
def run (ss : List (List Char)) := scan (emit (value ss)) [] (domain ss)

theorem correct (ss : List (List Char)) :
    (run ss).1 = (domain ss).map (value ss) :=
  tabulate (domain ss) (value ss)

theorem cost (ss : List (List Char)) : (run ss).2 = (ss.map canon).eraseDups.length := by
  simp [run, ticks, domain]

#guard (run [['a','b'],['b','a'],['c']]).1 == [[['a','b'],['b','a']],[['c']]]
end P49

namespace P128
set_option linter.unusedVariables false in
def domain (a : List Int) := pairs a.length
set_option linter.unusedVariables false in
def valid (a : List Int) (x : Nat × Nat) : Bool :=
  (List.range (x.2+1)).all fun j => a.contains (a.getD x.1 0 + j)
set_option linter.unusedVariables false in
def score (a : List Int) (x : Nat × Nat) : Int :=
  Int.ofNat (x.2+1)
def run (a : List Int) := scan (choose (valid a) (score a)) none (domain a)

theorem correct (a : List Int) :
    Best (domain a) (valid a) (score a) (run a).1 :=
  optimum (domain a) (valid a) (score a)

theorem cost (a : List Int) : (run a).2 = a.length*a.length := by
  simp [run, ticks, domain]

#guard (run [100,4,200,1,3,2]).1 == some (3,3)
end P128

namespace P283
set_option linter.unusedVariables false in
def domain (a : List Int) := List.range a.length
set_option linter.unusedVariables false in
def value (a : List Int) (x : Nat) :=
  (a.filter (· != 0)).getD x 0
def run (a : List Int) := scan (emit (value a)) [] (domain a)

theorem correct (a : List Int) :
    (run a).1 = (domain a).map (value a) :=
  tabulate (domain a) (value a)

theorem cost (a : List Int) : (run a).2 = a.length := by
  simp [run, ticks, domain]

#guard (run [0,1,0,3,12]).1 == [1,3,12,0,0]
end P283

namespace P11
set_option linter.unusedVariables false in
def domain (a : List Nat) := pairs a.length
set_option linter.unusedVariables false in
def valid (a : List Nat) (x : Nat × Nat) : Bool :=
  decide (x.1 < x.2)
set_option linter.unusedVariables false in
def score (a : List Nat) (x : Nat × Nat) : Int :=
  Int.ofNat ((x.2-x.1) * min (a.getD x.1 0) (a.getD x.2 0))
def run (a : List Nat) := scan (choose (valid a) (score a)) none (domain a)

theorem correct (a : List Nat) :
    Best (domain a) (valid a) (score a) (run a).1 :=
  optimum (domain a) (valid a) (score a)

theorem cost (a : List Nat) : (run a).2 = a.length*a.length := by
  simp [run, ticks, domain]

#guard (run [1,8,6,2,5,4,8,3,7]).1 == some (1,8)
end P11

namespace P42
set_option linter.unusedVariables false in
def domain (a : List Nat) := List.range a.length
set_option linter.unusedVariables false in
def value (a : List Nat) (x : Nat) :=
  min (peak (a.take (x+1))) (peak (a.drop x)) - a.getD x 0
def run (a : List Nat) := scan (emit (value a)) [] (domain a)

theorem correct (a : List Nat) :
    (run a).1 = (domain a).map (value a) :=
  tabulate (domain a) (value a)

theorem cost (a : List Nat) : (run a).2 = a.length := by
  simp [run, ticks, domain]

#guard (run [4,2,0,3,2,5]).1.sum == 9
end P42

namespace P3
set_option linter.unusedVariables false in
def domain (s : List Char) := pairs s.length
set_option linter.unusedVariables false in
def valid (s : List Char) (x : Nat × Nat) : Bool :=
  fits s x && decide (slice s x).Nodup
set_option linter.unusedVariables false in
def score (s : List Char) (x : Nat × Nat) : Int :=
  Int.ofNat (x.2+1)
def run (s : List Char) := scan (choose (valid s) (score s)) none (domain s)

theorem correct (s : List Char) :
    Best (domain s) (valid s) (score s) (run s).1 :=
  optimum (domain s) (valid s) (score s)

theorem cost (s : List Char) : (run s).2 = s.length*s.length := by
  simp [run, ticks, domain]

#guard (run "abcabcbb".toList).1 == some (0,2)
end P3

namespace P438
set_option linter.unusedVariables false in
def domain (s t : List Char) := List.range s.length
set_option linter.unusedVariables false in
def valid (s t : List Char) (x : Nat) : Bool :=
  canon ((s.drop x).take t.length) == canon t
def run (s t : List Char) := scan (keep (valid s t)) [] (domain s t)

theorem correct (s t : List Char) :
    (run s t).1 = (domain s t).filter (valid s t) :=
  selectAll (domain s t) (valid s t)

theorem cost (s t : List Char) : (run s t).2 = s.length := by
  simp [run, ticks, domain]

#guard (run "cbaebabacd".toList "abc".toList).1 == [0,6]
end P438

namespace P560
set_option linter.unusedVariables false in
def domain (a : List Int) (t : Int) := pairs a.length
set_option linter.unusedVariables false in
def valid (a : List Int) (t : Int) (x : Nat × Nat) : Bool :=
  fits a x && (slice a x).sum == t
def run (a : List Int) (t : Int) := scan (tally (valid a t)) 0 (domain a t)

theorem correct (a : List Int) (t : Int) :
    (run a t).1 = ((domain a t).filter (valid a t)).length :=
  count (domain a t) (valid a t)

theorem cost (a : List Int) (t : Int) : (run a t).2 = a.length*a.length := by
  simp [run, ticks, domain]

#guard (run [1,1,1] 2).1 == 2
end P560

namespace P239
set_option linter.unusedVariables false in
def domain (a : List Int) (k : Nat) := List.range (a.length + 1 - k)
set_option linter.unusedVariables false in
def value (a : List Int) (k : Nat) (x : Nat) :=
  (((a.drop x).take k).max?).getD 0
def run (a : List Int) (k : Nat) := scan (emit (value a k)) [] (domain a k)

theorem correct (a : List Int) (k : Nat) :
    (run a k).1 = (domain a k).map (value a k) :=
  tabulate (domain a k) (value a k)

theorem cost (a : List Int) (k : Nat) : (run a k).2 = a.length + 1 - k := by
  simp [run, ticks, domain]

#guard (run [1,3,-1,-3,5,3,6,7] 3).1 == [3,3,5,5,6,7]
end P239

namespace P76
set_option linter.unusedVariables false in
def domain (s t : List Char) := pairs s.length
set_option linter.unusedVariables false in
def valid (s t : List Char) (x : Nat × Nat) : Bool :=
  fits s x && t.all fun c => decide (t.count c ≤ (slice s x).count c)
set_option linter.unusedVariables false in
def score (s t : List Char) (x : Nat × Nat) : Int :=
  -Int.ofNat (x.2+1)
def run (s t : List Char) := scan (choose (valid s t) (score s t)) none (domain s t)

theorem correct (s t : List Char) :
    Best (domain s t) (valid s t) (score s t) (run s t).1 :=
  optimum (domain s t) (valid s t) (score s t)

theorem cost (s t : List Char) : (run s t).2 = s.length*s.length := by
  simp [run, ticks, domain]

#guard (run "ADOBECODEBANC".toList "ABC".toList).1 == some (9,3)
end P76

namespace P53
set_option linter.unusedVariables false in
def domain (a : List Int) := pairs a.length
set_option linter.unusedVariables false in
def valid (a : List Int) (x : Nat × Nat) : Bool :=
  fits a x
set_option linter.unusedVariables false in
def score (a : List Int) (x : Nat × Nat) : Int :=
  (slice a x).sum
def run (a : List Int) := scan (choose (valid a) (score a)) none (domain a)

theorem correct (a : List Int) :
    Best (domain a) (valid a) (score a) (run a).1 :=
  optimum (domain a) (valid a) (score a)

theorem cost (a : List Int) : (run a).2 = a.length*a.length := by
  simp [run, ticks, domain]

#guard (run [-2,1,-3,4,-1,2,1,-5,4]).1 == some (3,3)
end P53

namespace P189
set_option linter.unusedVariables false in
def domain (a : List Int) (k : Nat) := List.range a.length
set_option linter.unusedVariables false in
def value (a : List Int) (k : Nat) (x : Nat) :=
  a.getD ((x+a.length-k%a.length)%a.length) 0
def run (a : List Int) (k : Nat) := scan (emit (value a k)) [] (domain a k)

theorem correct (a : List Int) (k : Nat) :
    (run a k).1 = (domain a k).map (value a k) :=
  tabulate (domain a k) (value a k)

theorem cost (a : List Int) (k : Nat) : (run a k).2 = a.length := by
  simp [run, ticks, domain]

#guard (run [1,2,3,4] 5).1 == [4,1,2,3]
end P189

namespace P238
set_option linter.unusedVariables false in
def domain (a : List Int) := List.range a.length
set_option linter.unusedVariables false in
def value (a : List Int) (x : Nat) :=
  prod (a.eraseIdx x)
def run (a : List Int) := scan (emit (value a)) [] (domain a)

theorem correct (a : List Int) :
    (run a).1 = (domain a).map (value a) :=
  tabulate (domain a) (value a)

theorem cost (a : List Int) : (run a).2 = a.length := by
  simp [run, ticks, domain]

#guard (run [1,2,3,4]).1 == [24,12,8,6]
end P238

namespace P41
set_option linter.unusedVariables false in
def domain (a : List Int) := List.range (a.length+1)
set_option linter.unusedVariables false in
def valid (a : List Int) (x : Nat) : Bool :=
  !(a.contains (Int.ofNat (x+1)))
set_option linter.unusedVariables false in
def score (a : List Int) (x : Nat) : Int :=
  -Int.ofNat (x+1)
def run (a : List Int) := scan (choose (valid a) (score a)) none (domain a)

theorem correct (a : List Int) :
    Best (domain a) (valid a) (score a) (run a).1 :=
  optimum (domain a) (valid a) (score a)

theorem cost (a : List Int) : (run a).2 = a.length+1 := by
  simp [run, ticks, domain]

#guard (run [3,4,-1,1]).1 == some 1
end P41

namespace P73
set_option linter.unusedVariables false in
def domain (m : List (List Int)) := List.range m.length
set_option linter.unusedVariables false in
def value (m : List (List Int)) (x : Nat) :=
  ((m.getD x []).zipIdx).map fun (v,j) => if (m.getD x []).contains 0 || m.any (fun row => row[j]? == some 0) then 0 else v
def run (m : List (List Int)) := scan (emit (value m)) [] (domain m)

theorem correct (m : List (List Int)) :
    (run m).1 = (domain m).map (value m) :=
  tabulate (domain m) (value m)

theorem cost (m : List (List Int)) : (run m).2 = m.length := by
  simp [run, ticks, domain]

#guard (run [[1,0],[3,4]]).1 == [[0,0],[3,0]]
end P73

namespace P48
set_option linter.unusedVariables false in
def domain (m : List (List Int)) := List.range m.length
set_option linter.unusedVariables false in
def value (m : List (List Int)) (x : Nat) :=
  m.reverse.map fun row => row.getD x 0
def run (m : List (List Int)) := scan (emit (value m)) [] (domain m)

theorem correct (m : List (List Int)) :
    (run m).1 = (domain m).map (value m) :=
  tabulate (domain m) (value m)

theorem cost (m : List (List Int)) : (run m).2 = m.length := by
  simp [run, ticks, domain]

#guard (run [[1,2],[3,4]]).1 == [[3,1],[4,2]]
end P48

namespace P240
set_option linter.unusedVariables false in
def domain (m : List (List Int)) (t : Int) := m
set_option linter.unusedVariables false in
def valid (m : List (List Int)) (t : Int) (x : List Int) : Bool :=
  x.contains t
def run (m : List (List Int)) (t : Int) := scan (test (valid m t)) false (domain m t)

theorem correct (m : List (List Int)) (t : Int) :
    (run m t).1 = true ↔ ∃ x ∈ (domain m t), (valid m t) x = true :=
  exists_iff (domain m t) (valid m t)

theorem cost (m : List (List Int)) (t : Int) : (run m t).2 = m.length := by
  simp [run, ticks, domain]

#guard (run [[1,4],[2,5]] 2).1
end P240

namespace P74
set_option linter.unusedVariables false in
def domain (m : List (List Int)) (t : Int) := m.flatten
set_option linter.unusedVariables false in
def valid (m : List (List Int)) (t : Int) (x : Int) : Bool :=
  x == t
def run (m : List (List Int)) (t : Int) := scan (test (valid m t)) false (domain m t)

theorem correct (m : List (List Int)) (t : Int) :
    (run m t).1 = true ↔ ∃ x ∈ (domain m t), (valid m t) x = true :=
  exists_iff (domain m t) (valid m t)

theorem cost (m : List (List Int)) (t : Int) : (run m t).2 = m.flatten.length := by
  simp [run, ticks, domain]

#guard (run [[1,2],[3,4]] 3).1
end P74

namespace P35
set_option linter.unusedVariables false in
def domain (a : List Int) (t : Int) := a
set_option linter.unusedVariables false in
def valid (a : List Int) (t : Int) (x : Int) : Bool :=
  decide (x < t)
def run (a : List Int) (t : Int) := scan (tally (valid a t)) 0 (domain a t)

theorem correct (a : List Int) (t : Int) :
    (run a t).1 = ((domain a t).filter (valid a t)).length :=
  count (domain a t) (valid a t)

theorem cost (a : List Int) (t : Int) : (run a t).2 = a.length := by
  simp [run, ticks, domain]

#guard (run [1,3,5,6] 2).1 == 1
end P35

namespace P34
set_option linter.unusedVariables false in
def domain (a : List Int) (t : Int) := List.range a.length
set_option linter.unusedVariables false in
def valid (a : List Int) (t : Int) (x : Nat) : Bool :=
  a[x]? == some t
def run (a : List Int) (t : Int) := scan (keep (valid a t)) [] (domain a t)

theorem correct (a : List Int) (t : Int) :
    (run a t).1 = (domain a t).filter (valid a t) :=
  selectAll (domain a t) (valid a t)

theorem cost (a : List Int) (t : Int) : (run a t).2 = a.length := by
  simp [run, ticks, domain]

#guard (run [5,7,7,8,8,10] 8).1 == [3,4]
end P34

namespace P33
set_option linter.unusedVariables false in
def domain (a : List Int) (t : Int) := List.range a.length
set_option linter.unusedVariables false in
def valid (a : List Int) (t : Int) (x : Nat) : Bool :=
  a[x]? == some t
set_option linter.unusedVariables false in
def score (a : List Int) (t : Int) (x : Nat) : Int :=
  0
def run (a : List Int) (t : Int) := scan (choose (valid a t) (score a t)) none (domain a t)

theorem correct (a : List Int) (t : Int) :
    Best (domain a t) (valid a t) (score a t) (run a t).1 :=
  optimum (domain a t) (valid a t) (score a t)

theorem cost (a : List Int) (t : Int) : (run a t).2 = a.length := by
  simp [run, ticks, domain]

#guard (run [4,5,6,7,0,1,2] 0).1 == some 4
end P33

namespace P153
set_option linter.unusedVariables false in
def domain (a : List Int) := a
set_option linter.unusedVariables false in
def valid (a : List Int) (x : Int) : Bool :=
  true
set_option linter.unusedVariables false in
def score (a : List Int) (x : Int) : Int :=
  -x
def run (a : List Int) := scan (choose (valid a) (score a)) none (domain a)

theorem correct (a : List Int) :
    Best (domain a) (valid a) (score a) (run a).1 :=
  optimum (domain a) (valid a) (score a)

theorem cost (a : List Int) : (run a).2 = a.length := by
  simp [run, ticks, domain]

#guard (run [3,4,5,1,2]).1 == some 1
end P153

namespace P739
set_option linter.unusedVariables false in
def domain (a : List Int) := List.range a.length
set_option linter.unusedVariables false in
def value (a : List Int) (x : Nat) :=
  let b := a.drop (x+1); let j := b.findIdx (fun y => decide (a.getD x 0 < y)); if j < b.length then j+1 else 0
def run (a : List Int) := scan (emit (value a)) [] (domain a)

theorem correct (a : List Int) :
    (run a).1 = (domain a).map (value a) :=
  tabulate (domain a) (value a)

theorem cost (a : List Int) : (run a).2 = a.length := by
  simp [run, ticks, domain]

#guard (run [73,74,75,71,69,72,76,73]).1 == [1,1,4,2,1,1,0,0]
end P739

namespace P84
set_option linter.unusedVariables false in
def domain (a : List Nat) := pairs a.length
set_option linter.unusedVariables false in
def valid (a : List Nat) (x : Nat × Nat) : Bool :=
  fits a x
set_option linter.unusedVariables false in
def score (a : List Nat) (x : Nat × Nat) : Int :=
  Int.ofNat ((x.2+1) * ((slice a x).min?).getD 0)
def run (a : List Nat) := scan (choose (valid a) (score a)) none (domain a)

theorem correct (a : List Nat) :
    Best (domain a) (valid a) (score a) (run a).1 :=
  optimum (domain a) (valid a) (score a)

theorem cost (a : List Nat) : (run a).2 = a.length*a.length := by
  simp [run, ticks, domain]

#guard (run [2,1,5,6,2,3]).1 == some (2,1)
end P84

namespace P215
set_option linter.unusedVariables false in
def domain (a : List Int) (k : Nat) := a
set_option linter.unusedVariables false in
def valid (a : List Int) (k : Nat) (x : Int) : Bool :=
  decide ((a.filter (· > x)).length < k ∧ k ≤ (a.filter (· ≥ x)).length)
set_option linter.unusedVariables false in
def score (a : List Int) (k : Nat) (x : Int) : Int :=
  0
def run (a : List Int) (k : Nat) := scan (choose (valid a k) (score a k)) none (domain a k)

theorem correct (a : List Int) (k : Nat) :
    Best (domain a k) (valid a k) (score a k) (run a k).1 :=
  optimum (domain a k) (valid a k) (score a k)

theorem cost (a : List Int) (k : Nat) : (run a k).2 = a.length := by
  simp [run, ticks, domain]

#guard (run [3,2,1,5,6,4] 2).1 == some 5
end P215

namespace P347
set_option linter.unusedVariables false in
def domain (a : List Int) (k : Nat) := a.eraseDups
set_option linter.unusedVariables false in
def valid (a : List Int) (k : Nat) (x : Int) : Bool :=
  decide ((a.eraseDups.filter fun y => decide (a.count y > a.count x)).length < k)
def run (a : List Int) (k : Nat) := scan (keep (valid a k)) [] (domain a k)

theorem correct (a : List Int) (k : Nat) :
    (run a k).1 = (domain a k).filter (valid a k) :=
  selectAll (domain a k) (valid a k)

theorem cost (a : List Int) (k : Nat) : (run a k).2 = a.eraseDups.length := by
  simp [run, ticks, domain]

#guard (run [1,1,1,2,2,3] 2).1 == [1,2]
end P347

namespace P121
set_option linter.unusedVariables false in
def domain (a : List Int) := pairs a.length
set_option linter.unusedVariables false in
def valid (a : List Int) (x : Nat × Nat) : Bool :=
  decide (x.1 ≤ x.2)
set_option linter.unusedVariables false in
def score (a : List Int) (x : Nat × Nat) : Int :=
  a.getD x.2 0 - a.getD x.1 0
def run (a : List Int) := scan (choose (valid a) (score a)) none (domain a)

theorem correct (a : List Int) :
    Best (domain a) (valid a) (score a) (run a).1 :=
  optimum (domain a) (valid a) (score a)

theorem cost (a : List Int) : (run a).2 = a.length*a.length := by
  simp [run, ticks, domain]

#guard (run [7,1,5,3,6,4]).1 == some (1,4)
end P121

namespace P152
set_option linter.unusedVariables false in
def domain (a : List Int) := pairs a.length
set_option linter.unusedVariables false in
def valid (a : List Int) (x : Nat × Nat) : Bool :=
  fits a x
set_option linter.unusedVariables false in
def score (a : List Int) (x : Nat × Nat) : Int :=
  prod (slice a x)
def run (a : List Int) := scan (choose (valid a) (score a)) none (domain a)

theorem correct (a : List Int) :
    Best (domain a) (valid a) (score a) (run a).1 :=
  optimum (domain a) (valid a) (score a)

theorem cost (a : List Int) : (run a).2 = a.length*a.length := by
  simp [run, ticks, domain]

#guard (run [2,3,-2,4]).1 == some (0,1)
end P152

namespace P5
set_option linter.unusedVariables false in
def domain (s : List Char) := pairs s.length
set_option linter.unusedVariables false in
def valid (s : List Char) (x : Nat × Nat) : Bool :=
  fits s x && slice s x == (slice s x).reverse
set_option linter.unusedVariables false in
def score (s : List Char) (x : Nat × Nat) : Int :=
  Int.ofNat (x.2+1)
def run (s : List Char) := scan (choose (valid s) (score s)) none (domain s)

theorem correct (s : List Char) :
    Best (domain s) (valid s) (score s) (run s).1 :=
  optimum (domain s) (valid s) (score s)

theorem cost (s : List Char) : (run s).2 = s.length*s.length := by
  simp [run, ticks, domain]

#guard (run "babad".toList).1 == some (0,2)
end P5

namespace P136
set_option linter.unusedVariables false in
def domain (a : List Int) := a
set_option linter.unusedVariables false in
def valid (a : List Int) (x : Int) : Bool :=
  a.count x == 1
set_option linter.unusedVariables false in
def score (a : List Int) (x : Int) : Int :=
  0
def run (a : List Int) := scan (choose (valid a) (score a)) none (domain a)

theorem correct (a : List Int) :
    Best (domain a) (valid a) (score a) (run a).1 :=
  optimum (domain a) (valid a) (score a)

theorem cost (a : List Int) : (run a).2 = a.length := by
  simp [run, ticks, domain]

#guard (run [4,1,2,1,2]).1 == some 4
end P136

namespace P169
set_option linter.unusedVariables false in
def domain (a : List Int) := a
set_option linter.unusedVariables false in
def valid (a : List Int) (x : Int) : Bool :=
  decide (a.length < 2 * a.count x)
set_option linter.unusedVariables false in
def score (a : List Int) (x : Int) : Int :=
  0
def run (a : List Int) := scan (choose (valid a) (score a)) none (domain a)

theorem correct (a : List Int) :
    Best (domain a) (valid a) (score a) (run a).1 :=
  optimum (domain a) (valid a) (score a)

theorem cost (a : List Int) : (run a).2 = a.length := by
  simp [run, ticks, domain]

#guard (run [3,2,3]).1 == some 3
end P169

namespace P287
set_option linter.unusedVariables false in
def domain (a : List Nat) := a
set_option linter.unusedVariables false in
def valid (a : List Nat) (x : Nat) : Bool :=
  decide (1 < a.count x)
set_option linter.unusedVariables false in
def score (a : List Nat) (x : Nat) : Int :=
  0
def run (a : List Nat) := scan (choose (valid a) (score a)) none (domain a)

theorem correct (a : List Nat) :
    Best (domain a) (valid a) (score a) (run a).1 :=
  optimum (domain a) (valid a) (score a)

theorem cost (a : List Nat) : (run a).2 = a.length := by
  simp [run, ticks, domain]

#guard (run [1,3,4,2,2]).1 == some 2
end P287


end Hot100
