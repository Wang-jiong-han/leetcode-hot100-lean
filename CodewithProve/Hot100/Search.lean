import CodewithProve.Hot100.Arrays

namespace Hot100

def adjacent (p : α → α → Bool) (a : List α) := (a.zip a.tail).all fun (u,v) => p u v
def width (m : List (List α)) := (m.headD []).length
def neighbors (w u v : Nat) :=
  let i := min u v
  let j := max u v
  decide (i + w = j ∨ (i+1 = j ∧ i/w = j/w))

def letters (n : Nat) :=
  (["","","abc","def","ghi","jkl","mno","pqrs","tuv","wxyz"].getD n "").toList

def balanced (xs : List Bool) :=
  xs.count true == xs.count false &&
    (List.range xs.length).all fun i =>
      let t := xs.take (i+1)
      decide (t.count false ≤ t.count true)

-- Positions after which to cut. The last position is implicit.
def cuts (s : List α) (xs : List Nat) :=
  let ends := xs.map (· + 1)
  ((0 :: ends).zip (ends ++ [s.length])).map fun (i,j) => (s.drop i).take (j-i)

def route (a xs : List Nat) :=
  xs.head? == some 0 && xs.getLast? == some (a.length-1) &&
  adjacent (fun i j => decide (j ≤ i + a.getD i 0)) xs

def pascalRow : Nat → List Nat
  | 0 => [1]
  | n+1 => let r := pascalRow n; List.zipWith (· + ·) (0::r) (r ++ [0])

def pathSum (a : List (List Nat)) (i j : Nat) : List Bool → Nat
  | [] => (a.getD i []).getD j 0
  | h::t => (a.getD i []).getD j 0 +
      pathSum a (if h then i+1 else i) (if h then j else j+1) t

-- Alignment steps: stop padding, delete, insert, match/substitute.
def edit : List Char → List Char → List Nat → Option Nat
  | [], [], ops => if ops.all (· == 0) then some 0 else none
  | _::a, b, 1::ops => (edit a b ops).map (· + 1)
  | a, _::b, 2::ops => (edit a b ops).map (· + 1)
  | u::a, v::b, 3::ops => (edit a b ops).map (· + if u == v then 0 else 1)
  | _, _, _ => none
termination_by _ _ ops => ops.length

namespace P46
set_option linter.unusedVariables false in
def domain (a : List Int) := words a a.length
set_option linter.unusedVariables false in
def valid (a : List Int) (x : List Int) : Bool :=
  decide x.Nodup
def run (a : List Int) := scan (keep (valid a)) [] (domain a)

theorem correct (a : List Int) :
    (run a).1 = (domain a).filter (valid a) :=
  selectAll (domain a) (valid a)

theorem cost (a : List Int) : (run a).2 = a.length ^ a.length := by
  simp [run, ticks, domain]

#guard (run [1,2,3]).1.length == 6
end P46

namespace P78
set_option linter.unusedVariables false in
def domain (a : List Int) := subsets a
set_option linter.unusedVariables false in
def valid (a : List Int) (x : List Int) : Bool :=
  true
def run (a : List Int) := scan (keep (valid a)) [] (domain a)

theorem correct (a : List Int) :
    (run a).1 = (domain a).filter (valid a) :=
  selectAll (domain a) (valid a)

theorem cost (a : List Int) : (run a).2 = 2 ^ a.length := by
  simp [run, ticks, domain]

#guard (run [1,2]).1 == [[],[2],[1],[1,2]]
end P78

namespace P17
set_option linter.unusedVariables false in
def domain (ds : List Nat) := words (List.range 4) ds.length
set_option linter.unusedVariables false in
def valid (ds : List Nat) (x : List Nat) : Bool :=
  !ds.isEmpty && (ds.zip x).all fun (d,i) => decide (i < (letters d).length)
def run (ds : List Nat) := scan (keep (valid ds)) [] (domain ds)

theorem correct (ds : List Nat) :
    (run ds).1 = (domain ds).filter (valid ds) :=
  selectAll (domain ds) (valid ds)

theorem cost (ds : List Nat) : (run ds).2 = 4 ^ ds.length := by
  simp [run, ticks, domain]

#guard (run [2,3]).1.length == 9
end P17

namespace P39
set_option linter.unusedVariables false in
def domain (a : List Nat) (t : Nat) := words (0::a) t
set_option linter.unusedVariables false in
def valid (a : List Nat) (t : Nat) (x : List Nat) : Bool :=
  x.sum == t && decide (x.Pairwise (· ≤ ·))
def run (a : List Nat) (t : Nat) := scan (keep (valid a t)) [] (domain a t)

theorem correct (a : List Nat) (t : Nat) :
    (run a t).1 = (domain a t).filter (valid a t) :=
  selectAll (domain a t) (valid a t)

theorem cost (a : List Nat) (t : Nat) : (run a t).2 = (a.length+1)^t := by
  simp [run, ticks, domain]

#guard (run [2,3] 4).1 == [[0,0,2,2]]
end P39

namespace P22
set_option linter.unusedVariables false in
def domain (n : Nat) := words [true,false] (2*n)
set_option linter.unusedVariables false in
def valid (n : Nat) (x : List Bool) : Bool :=
  balanced x
def run (n : Nat) := scan (keep (valid n)) [] (domain n)

theorem correct (n : Nat) :
    (run n).1 = (domain n).filter (valid n) :=
  selectAll (domain n) (valid n)

theorem cost (n : Nat) : (run n).2 = 2 ^ (2*n) := by
  simp [run, ticks, domain]

#guard (run 3).1.length == 5
end P22

namespace P79
set_option linter.unusedVariables false in
def domain (m : List (List Char)) (s : List Char) := words (List.range m.flatten.length) s.length
set_option linter.unusedVariables false in
def valid (m : List (List Char)) (s : List Char) (x : List Nat) : Bool :=
  decide x.Nodup && (x.map (fun i => m.flatten.getD i ' ')) == s && adjacent (neighbors (width m)) x
def run (m : List (List Char)) (s : List Char) := scan (test (valid m s)) false (domain m s)

theorem correct (m : List (List Char)) (s : List Char) :
    (run m s).1 = true ↔ ∃ x ∈ (domain m s), (valid m s) x = true :=
  exists_iff (domain m s) (valid m s)

theorem cost (m : List (List Char)) (s : List Char) : (run m s).2 = m.flatten.length ^ s.length := by
  simp [run, ticks, domain]

#guard (run [['A','B'],['C','D']] ['A','B','D']).1
end P79

namespace P131
set_option linter.unusedVariables false in
def domain (s : List Char) := subsets (List.range (s.length-1))
set_option linter.unusedVariables false in
def valid (s : List Char) (x : List Nat) : Bool :=
  (cuts s x).all fun t => t == t.reverse
def run (s : List Char) := scan (keep (valid s)) [] (domain s)

theorem correct (s : List Char) :
    (run s).1 = (domain s).filter (valid s) :=
  selectAll (domain s) (valid s)

theorem cost (s : List Char) : (run s).2 = 2 ^ (s.length-1) := by
  simp [run, ticks, domain]

#guard (run "aab".toList).1.length == 2
end P131

namespace P51
set_option linter.unusedVariables false in
def domain (n : Nat) := words (List.range n) n
set_option linter.unusedVariables false in
def valid (n : Nat) (x : List Nat) : Bool :=
  decide x.Nodup && decide (x.zipIdx.map fun (v,i) => v+i).Nodup && decide (x.zipIdx.map fun (v,i) => (v:Int)-i).Nodup
def run (n : Nat) := scan (keep (valid n)) [] (domain n)

theorem correct (n : Nat) :
    (run n).1 = (domain n).filter (valid n) :=
  selectAll (domain n) (valid n)

theorem cost (n : Nat) : (run n).2 = n ^ n := by
  simp [run, ticks, domain]

#guard (run 4).1.length == 2
end P51

namespace P207
set_option linter.unusedVariables false in
def domain (n : Nat) (edges : List (Nat × Nat)) := words (List.range n) n
set_option linter.unusedVariables false in
def valid (n : Nat) (edges : List (Nat × Nat)) (x : List Nat) : Bool :=
  decide x.Nodup && edges.all fun (v,u) => decide (x.idxOf u < x.idxOf v)
def run (n : Nat) (edges : List (Nat × Nat)) := scan (test (valid n edges)) false (domain n edges)

theorem correct (n : Nat) (edges : List (Nat × Nat)) :
    (run n edges).1 = true ↔ ∃ x ∈ (domain n edges), (valid n edges) x = true :=
  exists_iff (domain n edges) (valid n edges)

theorem cost (n : Nat) (edges : List (Nat × Nat)) : (run n edges).2 = n ^ n := by
  simp [run, ticks, domain]

#guard (run 2 [(1,0)]).1 && !(run 2 [(1,0),(0,1)]).1
end P207

namespace P55
set_option linter.unusedVariables false in
def domain (a : List Nat) := subsets (List.range a.length)
set_option linter.unusedVariables false in
def valid (a : List Nat) (x : List Nat) : Bool :=
  route a x
def run (a : List Nat) := scan (test (valid a)) false (domain a)

theorem correct (a : List Nat) :
    (run a).1 = true ↔ ∃ x ∈ (domain a), (valid a) x = true :=
  exists_iff (domain a) (valid a)

theorem cost (a : List Nat) : (run a).2 = 2 ^ a.length := by
  simp [run, ticks, domain]

#guard (run [2,3,1,1,4]).1 && !(run [3,2,1,0,4]).1
end P55

namespace P45
set_option linter.unusedVariables false in
def domain (a : List Nat) := subsets (List.range a.length)
set_option linter.unusedVariables false in
def valid (a : List Nat) (x : List Nat) : Bool :=
  route a x
set_option linter.unusedVariables false in
def score (a : List Nat) (x : List Nat) : Int :=
  -Int.ofNat (x.length-1)
def run (a : List Nat) := scan (choose (valid a) (score a)) none (domain a)

theorem correct (a : List Nat) :
    Best (domain a) (valid a) (score a) (run a).1 :=
  optimum (domain a) (valid a) (score a)

theorem cost (a : List Nat) : (run a).2 = 2 ^ a.length := by
  simp [run, ticks, domain]

#guard (run [2,3,1,1,4]).1 == some [0,1,4]
end P45

namespace P763
set_option linter.unusedVariables false in
def domain (s : List Char) := subsets (List.range (s.length-1))
set_option linter.unusedVariables false in
def valid (s : List Char) (x : List Nat) : Bool :=
  let blocks := cuts s x; s.all fun c => (blocks.filter fun b => b.contains c).length == 1
set_option linter.unusedVariables false in
def score (s : List Char) (x : List Nat) : Int :=
  Int.ofNat x.length
def run (s : List Char) := scan (choose (valid s) (score s)) none (domain s)

theorem correct (s : List Char) :
    Best (domain s) (valid s) (score s) (run s).1 :=
  optimum (domain s) (valid s) (score s)

theorem cost (s : List Char) : (run s).2 = 2 ^ (s.length-1) := by
  simp [run, ticks, domain]

#guard (run "abac".toList).1 == some [2]
end P763

namespace P70
set_option linter.unusedVariables false in
def domain (n : Nat) := words [0,1,2] n
set_option linter.unusedVariables false in
def valid (n : Nat) (x : List Nat) : Bool :=
  x.sum == n && adjacent (fun u v => u == 0 || v != 0) x
def run (n : Nat) := scan (tally (valid n)) 0 (domain n)

theorem correct (n : Nat) :
    (run n).1 = ((domain n).filter (valid n)).length :=
  count (domain n) (valid n)

theorem cost (n : Nat) : (run n).2 = 3^n := by
  simp [run, ticks, domain]

#guard (run 4).1 == 5
end P70

namespace P118
set_option linter.unusedVariables false in
def domain (n : Nat) := List.range n
set_option linter.unusedVariables false in
def value (n : Nat) (x : Nat) :=
  pascalRow x
def run (n : Nat) := scan (emit (value n)) [] (domain n)

theorem correct (n : Nat) :
    (run n).1 = (domain n).map (value n) :=
  tabulate (domain n) (value n)

theorem cost (n : Nat) : (run n).2 = n := by
  simp [run, ticks, domain]

#guard (run 4).1 == [[1],[1,1],[1,2,1],[1,3,3,1]]
end P118

namespace P198
set_option linter.unusedVariables false in
def domain (a : List Nat) := subsets (List.range a.length)
set_option linter.unusedVariables false in
def valid (a : List Nat) (x : List Nat) : Bool :=
  adjacent (fun i j => decide (i+1 < j)) x
set_option linter.unusedVariables false in
def score (a : List Nat) (x : List Nat) : Int :=
  Int.ofNat (x.map (fun i => a.getD i 0)).sum
def run (a : List Nat) := scan (choose (valid a) (score a)) none (domain a)

theorem correct (a : List Nat) :
    Best (domain a) (valid a) (score a) (run a).1 :=
  optimum (domain a) (valid a) (score a)

theorem cost (a : List Nat) : (run a).2 = 2 ^ a.length := by
  simp [run, ticks, domain]

#guard (run [2,7,9,3,1]).1 == some [0,2,4]
end P198

namespace P279
set_option linter.unusedVariables false in
def domain (n : Nat) := words (List.range (n+1)) n
set_option linter.unusedVariables false in
def valid (n : Nat) (x : List Nat) : Bool :=
  (x.map (fun u => u*u)).sum == n
set_option linter.unusedVariables false in
def score (n : Nat) (x : List Nat) : Int :=
  -Int.ofNat (x.filter (· != 0)).length
def run (n : Nat) := scan (choose (valid n) (score n)) none (domain n)

theorem correct (n : Nat) :
    Best (domain n) (valid n) (score n) (run n).1 :=
  optimum (domain n) (valid n) (score n)

theorem cost (n : Nat) : (run n).2 = (n+1)^n := by
  simp [run, ticks, domain]

#guard ((run 4).1.map (score 4)) == some (-1)
end P279

namespace P322
set_option linter.unusedVariables false in
def domain (coins : List Nat) (t : Nat) := words (0::coins) t
set_option linter.unusedVariables false in
def valid (coins : List Nat) (t : Nat) (x : List Nat) : Bool :=
  x.sum == t
set_option linter.unusedVariables false in
def score (coins : List Nat) (t : Nat) (x : List Nat) : Int :=
  -Int.ofNat (x.filter (· != 0)).length
def run (coins : List Nat) (t : Nat) := scan (choose (valid coins t) (score coins t)) none (domain coins t)

theorem correct (coins : List Nat) (t : Nat) :
    Best (domain coins t) (valid coins t) (score coins t) (run coins t).1 :=
  optimum (domain coins t) (valid coins t) (score coins t)

theorem cost (coins : List Nat) (t : Nat) : (run coins t).2 = (coins.length+1)^t := by
  simp [run, ticks, domain]

#guard ((run [1,2] 3).1.map (score [1,2] 3)) == some (-2)
end P322

namespace P139
set_option linter.unusedVariables false in
def domain (s : List Char) (dict : List (List Char)) := subsets (List.range (s.length-1))
set_option linter.unusedVariables false in
def valid (s : List Char) (dict : List (List Char)) (x : List Nat) : Bool :=
  (cuts s x).all dict.contains
def run (s : List Char) (dict : List (List Char)) := scan (test (valid s dict)) false (domain s dict)

theorem correct (s : List Char) (dict : List (List Char)) :
    (run s dict).1 = true ↔ ∃ x ∈ (domain s dict), (valid s dict) x = true :=
  exists_iff (domain s dict) (valid s dict)

theorem cost (s : List Char) (dict : List (List Char)) : (run s dict).2 = 2 ^ (s.length-1) := by
  simp [run, ticks, domain]

#guard (run "abc".toList ["ab".toList,['c']]).1
end P139

namespace P300
set_option linter.unusedVariables false in
def domain (a : List Int) := subsets a
set_option linter.unusedVariables false in
def valid (a : List Int) (x : List Int) : Bool :=
  decide (x.Pairwise (· < ·))
set_option linter.unusedVariables false in
def score (a : List Int) (x : List Int) : Int :=
  Int.ofNat x.length
def run (a : List Int) := scan (choose (valid a) (score a)) none (domain a)

theorem correct (a : List Int) :
    Best (domain a) (valid a) (score a) (run a).1 :=
  optimum (domain a) (valid a) (score a)

theorem cost (a : List Int) : (run a).2 = 2 ^ a.length := by
  simp [run, ticks, domain]

#guard ((run [3,1,2,4]).1.map List.length) == some 3
end P300

namespace P416
set_option linter.unusedVariables false in
def domain (a : List Nat) := subsets a
set_option linter.unusedVariables false in
def valid (a : List Nat) (x : List Nat) : Bool :=
  2*x.sum == a.sum
def run (a : List Nat) := scan (test (valid a)) false (domain a)

theorem correct (a : List Nat) :
    (run a).1 = true ↔ ∃ x ∈ (domain a), (valid a) x = true :=
  exists_iff (domain a) (valid a)

theorem cost (a : List Nat) : (run a).2 = 2 ^ a.length := by
  simp [run, ticks, domain]

#guard (run [1,5,11,5]).1
end P416

namespace P32
set_option linter.unusedVariables false in
def domain (s : List Char) := pairs s.length
set_option linter.unusedVariables false in
def valid (s : List Char) (x : Nat × Nat) : Bool :=
  fits s x && balanced ((slice s x).map (· == '('))
set_option linter.unusedVariables false in
def score (s : List Char) (x : Nat × Nat) : Int :=
  Int.ofNat (x.2+1)
def run (s : List Char) := scan (choose (valid s) (score s)) none (domain s)

theorem correct (s : List Char) :
    Best (domain s) (valid s) (score s) (run s).1 :=
  optimum (domain s) (valid s) (score s)

theorem cost (s : List Char) : (run s).2 = s.length*s.length := by
  simp [run, ticks, domain]

#guard (run ")()())".toList).1 == some (1,3)
end P32

namespace P62
set_option linter.unusedVariables false in
def domain (m n : Nat) := words [true,false] (m+n-2)
set_option linter.unusedVariables false in
def valid (m n : Nat) (x : List Bool) : Bool :=
  x.count true == m-1
def run (m n : Nat) := scan (tally (valid m n)) 0 (domain m n)

theorem correct (m n : Nat) :
    (run m n).1 = ((domain m n).filter (valid m n)).length :=
  count (domain m n) (valid m n)

theorem cost (m n : Nat) : (run m n).2 = 2 ^ (m+n-2) := by
  simp [run, ticks, domain]

#guard (run 3 3).1 == 6
end P62

namespace P64
set_option linter.unusedVariables false in
def domain (a : List (List Nat)) := words [true,false] (a.length + width a - 2)
set_option linter.unusedVariables false in
def valid (a : List (List Nat)) (x : List Bool) : Bool :=
  x.count true == a.length-1
set_option linter.unusedVariables false in
def score (a : List (List Nat)) (x : List Bool) : Int :=
  -Int.ofNat (pathSum a 0 0 x)
def run (a : List (List Nat)) := scan (choose (valid a) (score a)) none (domain a)

theorem correct (a : List (List Nat)) :
    Best (domain a) (valid a) (score a) (run a).1 :=
  optimum (domain a) (valid a) (score a)

theorem cost (a : List (List Nat)) : (run a).2 = 2 ^ (a.length + width a - 2) := by
  simp [run, ticks, domain]

#guard ((run [[1,2],[1,1]]).1.map (score [[1,2],[1,1]])) == some (-3)
end P64

namespace P1143
set_option linter.unusedVariables false in
def domain (a b : List Char) := subsets a
set_option linter.unusedVariables false in
def valid (a b : List Char) (x : List Char) : Bool :=
  decide (x.Sublist b)
set_option linter.unusedVariables false in
def score (a b : List Char) (x : List Char) : Int :=
  Int.ofNat x.length
def run (a b : List Char) := scan (choose (valid a b) (score a b)) none (domain a b)

theorem correct (a b : List Char) :
    Best (domain a b) (valid a b) (score a b) (run a b).1 :=
  optimum (domain a b) (valid a b) (score a b)

theorem cost (a b : List Char) : (run a b).2 = 2 ^ a.length := by
  simp [run, ticks, domain]

#guard (run "abcde".toList "ace".toList).1 == some "ace".toList
end P1143

namespace P72
set_option linter.unusedVariables false in
def domain (a b : List Char) := words [0,1,2,3] (a.length+b.length)
set_option linter.unusedVariables false in
def valid (a b : List Char) (x : List Nat) : Bool :=
  (edit a b x).isSome
set_option linter.unusedVariables false in
def score (a b : List Char) (x : List Nat) : Int :=
  -Int.ofNat ((edit a b x).getD 0)
def run (a b : List Char) := scan (choose (valid a b) (score a b)) none (domain a b)

theorem correct (a b : List Char) :
    Best (domain a b) (valid a b) (score a b) (run a b).1 :=
  optimum (domain a b) (valid a b) (score a b)

theorem cost (a b : List Char) : (run a b).2 = 4^(a.length+b.length) := by
  simp [run, ticks, domain]

#guard ((run ['a'] ['b']).1.map (score ['a'] ['b'])) == some (-1)
end P72

namespace P31
set_option linter.unusedVariables false in
def domain (a : List Int) := words a.eraseDups a.length
set_option linter.unusedVariables false in
def valid (a : List Int) (x : List Int) : Bool :=
  x.mergeSort == a.mergeSort && decide (a < x)
set_option linter.unusedVariables false in
def score (a : List Int) (x : List Int) : Int :=
  -Int.ofNat ((words a.eraseDups a.length).filter fun y => decide (y < x)).length
def run (a : List Int) := scan (choose (valid a) (score a)) none (domain a)

theorem correct (a : List Int) :
    Best (domain a) (valid a) (score a) (run a).1 :=
  optimum (domain a) (valid a) (score a)

theorem cost (a : List Int) : (run a).2 = a.eraseDups.length ^ a.length := by
  simp [run, ticks, domain]

#guard (run [1,3,2]).1 == some [2,1,3]
end P31


end Hot100
