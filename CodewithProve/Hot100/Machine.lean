import Std

/- Small-step costs for the integer, single-pass fragment of solutions.py.
   A register, input access, literal, assignment, branch or scalar operation
   costs one. Tuples evaluate all RHSs in the old frame. The clock is an
   upper envelope: the longer branch pays for either execution. -/
namespace Hot100.Py
inductive R where | a | b | c deriving DecidableEq, Repr
abbrev Frame := Int × Int × Int

def get (s : Frame) : R → Int
  | .a => s.1
  | .b => s.2.1
  | .c => s.2.2

def set (s : Frame) (r : R) (v : Int) : Frame :=
  match r with
  | .a => (v,s.2)
  | .b => (s.1,v,s.2.2)
  | .c => (s.1,s.2.1,v)

inductive Op where | add | sub | mul | lo | hi | xor32 deriving Repr
def applyOp : Op → Int → Int → Int
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .lo => min
  | .hi => max
  | .xor32 => fun x y => (BitVec.ofInt 32 x ^^^ BitVec.ofInt 32 y).toInt

inductive E where
  | lit (z : Int)
  | reg (r : R)
  | input
  | bin (op : Op) (l r : E)
  | iteEq (l r yes no : E)
  deriving Repr

def E.eval (s : Frame) (x : Int) : E → Int
  | .lit z => z
  | .reg r => get s r
  | .input => x
  | .bin o a b => applyOp o (a.eval s x) (b.eval s x)
  | .iteEq a b y n => if a.eval s x = b.eval s x then y.eval s x else n.eval s x

def E.time (s : Frame) (x : Int) : E → Nat
  | .lit _ | .reg _ | .input => 1
  | .bin _ a b => a.time s x + b.time s x + 1
  | .iteEq a b y n => a.time s x + b.time s x + 2 +
      if a.eval s x = b.eval s x then y.time s x else n.time s x

def E.bound : E → Nat
  | .lit _ | .reg _ | .input => 1
  | .bin _ a b => a.bound + b.bound + 1
  | .iteEq a b y n => a.bound + b.bound + 2 + max y.bound n.bound

theorem E.bounded (e : E) (s : Frame) (x : Int) : e.time s x ≤ e.bound := by
  induction e <;> simp only [time,bound] <;> first | omega | split <;> omega

inductive Cmd where
  | assign (r : R) (e : E)
  | pair (r t : R) (e f : E)
  deriving Repr

def Cmd.exec (s : Frame) (x : Int) : Cmd → Frame
  | .assign r e => set s r (e.eval s x)
  | .pair r t e f => set (set s r (e.eval s x)) t (f.eval s x)

def Cmd.time (s : Frame) (x : Int) : Cmd → Nat
  | .assign _ e => e.time s x + 1
  | .pair _ _ e f => e.time s x + f.time s x + 2

def Cmd.bound : Cmd → Nat
  | .assign _ e => e.bound + 1
  | .pair _ _ e f => e.bound + f.bound + 2

theorem Cmd.bounded (c : Cmd) (s : Frame) (x : Int) : c.time s x ≤ c.bound := by
  cases c with
  | assign r e => exact Nat.succ_le_succ (e.bounded s x)
  | pair r t e f => exact Nat.add_le_add_right (Nat.add_le_add (e.bounded s x) (f.bounded s x)) _

def block (cmds : List Cmd) (x : Int) (s : Frame) : Frame × Nat :=
  match cmds with
  | [] => (s,0)
  | c::cs =>
    let r := block cs x (c.exec s x)
    (r.1, c.time s x + r.2)

theorem block_time (cmds : List Cmd) (x : Int) (s : Frame) :
    (block cmds x s).2 ≤ (cmds.map Cmd.bound).sum := by
  induction cmds generalizing s with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    simp only [block,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (c.bounded s x) (ih _)

structure Program where
  init : List Cmd
  body : List Cmd
  result : R
  deriving Repr

def Program.step (p : Program) (s : Frame) (x : Int) := (block p.body x s).1
def Program.start (p : Program) (initial : Int) := block p.init initial (0,0,0)

def loop (p : Program) (s : Frame) : List Int → Frame × Nat
  | [] => (s,1)
  | x::xs =>
    let a := block p.body x s
    let b := loop p a.1 xs
    (b.1, 4 + a.2 + b.2)

def Program.run (p : Program) (initial : Int) (xs : List Int) :=
  let start := p.start initial
  let final := loop p start.1 xs
  (get final.1 p.result, start.2 + final.2 + 4)

theorem loop_spec (p : Program) (s : Frame) (xs : List Int) :
    (loop p s xs).1 = xs.foldl p.step s ∧
    (loop p s xs).2 ≤ xs.length * (4 + (p.body.map Cmd.bound).sum) + 1 := by
  induction xs generalizing s with
  | nil => simp [loop]
  | cons x xs ih =>
    obtain ⟨hv,ht⟩ := ih (block p.body x s).1
    have := block_time p.body x s
    simp only [loop,List.foldl_cons,Program.step,List.length_cons,Nat.add_mul,Nat.one_mul]
    exact ⟨hv,by omega⟩

theorem Program.value (p : Program) (initial : Int) (xs : List Int) :
    (p.run initial xs).1 = get (xs.foldl p.step (p.start initial).1) p.result := by
  simp only [run,(loop_spec ..).1]

theorem Program.time (p : Program) (initial : Int) (xs : List Int) :
    (p.run initial xs).2 ≤ xs.length * (4 + (p.body.map Cmd.bound).sum) +
      ((p.init.map Cmd.bound).sum + 5) := by
  have hs : (p.start initial).2 ≤ _ := block_time p.init initial (0,0,0)
  have := (loop_spec p (p.start initial).1 xs).2
  unfold run
  simp only
  omega

end Hot100.Py
