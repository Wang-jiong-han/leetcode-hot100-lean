import CodewithProve.Hot100.Lists
import CodewithProve.ThreeSumComplexity

namespace Hot100

namespace P15
abbrev run := ThreeSum.Complexity.runTimed
theorem correct (a : Array Int) :
    (run a).1.Nodup ∧ ∀ t, t ∈ (run a).1 ↔ ThreeSum.Valid a t := by
  rw [show (run a).1 = ThreeSum.run a from ThreeSum.Complexity.runTimed_value a]
  exact ThreeSum.implementation_correct a
theorem cost : ThreeSum.Complexity.QuadraticUpper ThreeSum.Complexity.work :=
  ThreeSum.Complexity.current_algorithm_quadratic_upper
#guard (run #[0,0,0]).1 == [(0,0,0)]
end P15

-- Operational semantics of a finite command history.
inductive Executes (step : σ → α → σ) : σ → List α → σ → Prop where
  | empty (s) : Executes step s [] s
  | next {s a xs r} : Executes step (step s a) xs r → Executes step s (a::xs) r

def drive (step : σ → α → σ) (s : σ) : List α → σ × Nat
  | [] => (s,0)
  | a::xs => let r := drive step (step s a) xs; (r.1,r.2+1)

theorem history (step : σ → α → σ) (s : σ) (xs : List α) :
    Executes step s xs (drive step s xs).1 := by
  induction xs generalizing s with
  | nil => exact .empty _
  | cons _ _ ih => exact .next (ih _)

theorem commands (step : σ → α → σ) (s : σ) (xs : List α) :
    (drive step s xs).2 = xs.length := by
  induction xs generalizing s <;> simp_all [drive]

namespace P56
abbrev Interval := Int × Int
def step (s : List Interval) (x : Interval) :=
  match s with
  | [] => [x]
  | y::ys => if y.2 < x.1 then x::s else (y.1,max y.2 x.2)::ys
def byStart (a : List Interval) := a.mergeSort fun u v => decide (u.1 ≤ v.1)
def run (a : List Interval) := drive step [] (byStart a)
theorem correct (a : List Interval) : Executes step [] (byStart a) (run a).1 := history ..
theorem cost (a : List Interval) : (run a).2 = a.length := by
  simp [run,commands,byStart]
#guard (run [(1,3),(8,10),(2,6)]).1.reverse == [(1,6),(8,10)]
end P56

namespace P146
inductive Cmd where
  | get (k : Nat)
  | put (k v : Nat)
abbrev State := List (Nat × Nat) × List (Option Nat)
def step (cap : Nat) (s : State) (c : Cmd) : State :=
  let k := match c with | .get i | .put i _ => i
  let rest := s.1.filter fun e => e.1 != k
  match c with
  | .put _ v => (((k,v)::rest).take cap, s.2)
  | .get _ =>
    match s.1.lookup k with
    | none => (s.1, none::s.2)
    | some v => ((k,v)::rest, some v::s.2)
def run (cap : Nat) (xs : List Cmd) := drive (step cap) ([],[]) xs
theorem correct (cap : Nat) (xs : List Cmd) : Executes (step cap) ([],[]) xs (run cap xs).1 := history ..
theorem cost (cap : Nat) (xs : List Cmd) : (run cap xs).2 = xs.length := commands ..
#guard (run 2 [.put 1 3,.put 2 4,.get 1,.put 3 5,.get 2]).1.2 == [none,some 3]
end P146

namespace P208
inductive Cmd where
  | insert (s : String)
  | search (s : String)
  | startsWith (s : String)
def step (s : List String × List Bool) : Cmd → List String × List Bool
  | .insert t => (t::s.1,s.2)
  | .search t => (s.1,s.1.contains t::s.2)
  | .startsWith t => (s.1,(s.1.any fun word => word.startsWith t)::s.2)
def run (xs : List Cmd) := drive step ([],[]) xs
theorem correct (xs : List Cmd) : Executes step ([],[]) xs (run xs).1 := history ..
theorem cost (xs : List Cmd) : (run xs).2 = xs.length := commands ..
#guard (run [.insert "abc",.startsWith "ab",.search "ab"]).1.2 == [false,true]
end P208

namespace P155
inductive Cmd where
  | push (v : Int)
  | pop | top | getMin
abbrev State := List Int × List (Option Int)
def step (s : State) : Cmd → State
  | .push v => (v::s.1,s.2)
  | .pop => (s.1.tail,s.2)
  | .top => (s.1,s.1.head?::s.2)
  | .getMin => (s.1,s.1.min?::s.2)
def run (xs : List Cmd) := drive step ([],[]) xs
theorem correct (xs : List Cmd) : Executes step ([],[]) xs (run xs).1 := history ..
theorem cost (xs : List Cmd) : (run xs).2 = xs.length := commands ..
#guard (run [.push 3,.push 1,.getMin,.pop,.top]).1.2 == [some 3,some 1]
end P155

namespace P295
inductive Cmd where
  | add (v : Int)
  | median
-- Store twice the median to avoid floating-point arithmetic.
def step (s : List Int × List Int) : Cmd → List Int × List Int
  | .add v => (v::s.1,s.2)
  | .median => (s.1,(P4.run s.1 []).1.sum::s.2)
def run (xs : List Cmd) := drive step ([],[]) xs
theorem correct (xs : List Cmd) : Executes step ([],[]) xs (run xs).1 := history ..
theorem cost (xs : List Cmd) : (run xs).2 = xs.length := commands ..
#guard (run [.add 1,.add 2,.median,.add 3,.median]).1.2 == [4,3]
end P295

namespace P20
def step (s : Option (List Char)) (c : Char) : Option (List Char) := do
  let xs ← s
  match c with
  | '(' => return ')'::xs
  | '[' => return ']'::xs
  | '{' => return '}'::xs
  | _ => if xs.head? == some c then some xs.tail else none
def run (xs : List Char) := drive step (some []) xs
theorem correct (xs : List Char) : Executes step (some []) xs (run xs).1 := history ..
theorem cost (xs : List Char) : (run xs).2 = xs.length := commands ..
#guard (run "([]){}".toList).1 == some [] && (run "([)]".toList).1 == none
end P20

namespace P394
abbrev State := List (String × Nat) × String × Nat
def step (s : State) (c : Char) : State :=
  let (stack,acc,n) := s
  if c.isDigit then (stack,acc,10*n+(c.toNat-'0'.toNat))
  else if c == '[' then ((acc,n)::stack,"",0)
  else if c == ']' then
    let (prev,k) := stack.headD ("",0)
    (stack.tail,prev ++ String.join (List.replicate k acc),0)
  else (stack,acc.push c,0)
def run (xs : List Char) := drive step ([],"",0) xs
theorem correct (xs : List Char) : Executes step ([],"",0) xs (run xs).1 := history ..
theorem cost (xs : List Char) : (run xs).2 = xs.length := commands ..
#guard (run "3[a2[c]]".toList).1.2.1 == "accaccacc"
end P394

end Hot100
