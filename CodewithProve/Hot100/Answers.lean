import CodewithProve.Hot100.Probes
namespace Hot100

-- Decode witnesses. A separate file keeps the core optimization theorem
-- visible: the witness (rather than just its score) is available to audit.
def P128.answer (a : List Int) := ((run a).1.map fun x => x.2+1).getD 0
def P11.answer (a : List Nat) := ((run a).1.map (score a)).getD 0
def P42.answer (a : List Nat) := (run a).1.sum
def P3.answer (s : List Char) := ((run s).1.map fun x => x.2+1).getD 0
def P76.answer (s t : List Char) := ((run s t).1.map (slice s)).getD []
def P53.answer (a : List Int) := ((run a).1.map (score a)).getD 0
def P56.answer (a : List Interval) := (run a).1.reverse
def P41.answer (a : List Int) := ((run a).1.getD a.length)+1
def P160.answer (a b : List Nat) := (run a b).1.bind fun i => a[i]?
def P142.answer (a : List Nat) := (run a).1.bind fun i => a[i]?
def P543.answer (t : Tree) := (run t).1.2
def P994.answer (a : List (List Nat)) := ((run a).1.map Int.ofNat).getD (-1)
def P17.answer (ds : List Nat) :=
  (run ds).1.map fun indices => (ds.zip indices).map fun (d,i) => (letters d).getD i ' '
def P39.answer (a : List Nat) (t : Nat) := (run a t).1.map fun x => x.filter (· != 0)
def P22.answer (n : Nat) := (run n).1.map fun x => x.map fun b => if b then '(' else ')'
def P131.answer (s : List Char) := (run s).1.map (cuts s)
def P51.answer (n : Nat) :=
  (run n).1.map fun cols => cols.map fun c =>
    (List.range n).map fun j => if j == c then 'Q' else '.'
def P34.answer (a : List Int) (t : Int) :=
  let hits := (run a t).1
  [hits.head?,hits.getLast?].map fun i => (i.map Int.ofNat).getD (-1)
def P33.answer (a : List Int) (t : Int) := ((run a t).1.map Int.ofNat).getD (-1)
-- Twice the median, exact even on very large integers.
def P4.twiceMedian (a b : List Int) := (run a b).1.sum
def P20.answer (s : List Char) := (run s).1 == some []
def P394.answer (s : List Char) := (run s).1.2.1
def P84.answer (a : List Nat) := ((run a).1.map (score a)).getD 0
def P121.answer (a : List Int) := ((run a).1.map (score a)).getD 0
def P45.answer (a : List Nat) := ((run a).1.map fun x => x.length-1).getD 0
def P763.answer (s : List Char) := (cuts s ((run s).1.getD [])).map List.length
def P198.answer (a : List Nat) := ((run a).1.map (score a)).getD 0
def P279.answer (n : Nat) := -((run n).1.map (score n)).getD 0
def P322.answer (a : List Nat) (t : Nat) := -((run a t).1.map (score a t)).getD 1
def P300.answer (a : List Int) := ((run a).1.getD []).length
def P152.answer (a : List Int) := ((run a).1.map (score a)).getD 0
def P32.answer (s : List Char) := ((run s).1.map fun x => x.2+1).getD 0
def P64.answer (a : List (List Nat)) := -((run a).1.map (score a)).getD 0
def P5.answer (s : List Char) := ((run s).1.map (slice s)).getD []
def P1143.answer (a b : List Char) := ((run a b).1.getD []).length
def P72.answer (a b : List Char) := -((run a b).1.map (score a b)).getD 0
def P31.answer (a : List Int) := (run a).1.getD a.mergeSort

#guard P11.answer [1,8,6,2,5,4,8,3,7] == 49
#guard P41.answer [1,2,0] == 3
#guard P76.answer "ADOBECODEBANC".toList "ABC".toList == "BANC".toList
#guard P160.answer [1,2,9] [3,9] == some 9
#guard P142.answer [4,7,8,7] == some 7
#guard (P17.answer [7,9]).length == 16
#guard P39.answer [2,3] 4 == [[2,2]]
#guard P34.answer [1,2,2,4] 2 == [1,2]
#guard P4.twiceMedian [1,2] [3,4] == 5
#guard P322.answer [2] 3 == -1
#guard P31.answer [3,2,1] == [1,2,3]
#guard P31.answer [1,1,2] == [1,2,1]
#guard P72.answer ['a'] ['b'] == 1
end Hot100
