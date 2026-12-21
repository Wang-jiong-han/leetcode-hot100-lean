import CodewithProve.Hot100.MedianBound
namespace Hot100.P208
inductive Action where
  | insert (word : Word)
  | lookup (exactWord : Bool) (word : Word)

-- Each query observes only preceding inserts. Results are in command order.
inductive History : List Word → List Action → List Bool → Prop where
  | done (ws) : History ws [] []
  | ins {ws w cs ys} : History (w::ws) cs ys → History ws (.insert w::cs) ys
  | query {ws b w cs y ys} :
    (y = true ↔ ∃ u ∈ ws, if b then w = u else w <+: u) →
    History ws cs ys → History ws (.lookup b w::cs) (y::ys)

def execute (t : Trie) : List Action → List Bool × Nat
  | [] => ([],2)
  | .insert w::cs =>
    let p := put t w
    let z := execute p.1 cs
    (z.1,z.2+p.2+3)
  | .lookup b w::cs =>
    let p := ask t b w
    let z := execute t cs
    (p.1::z.1,z.2+p.2+4)

def budget : List Action → Nat
  | [] => 2
  | .insert w::cs => budget cs+180*w.length+113
  | .lookup _ w::cs => budget cs+6*w.length+9

theorem execute_ok (ws : List Word) (cs : List Action) :
    History ws cs (execute (wordsTrie ws).1 cs).1 ∧
    (execute (wordsTrie ws).1 cs).2 = budget cs := by
  induction cs generalizing ws with
  | nil => exact ⟨.done _,rfl⟩
  | cons c cs ih =>
    cases c with
    | insert w =>
      obtain ⟨p,h⟩ := ih (w::ws)
      exact ⟨.ins p,by simp only [wordsTrie] at h;simp only [execute,budget,h,(costs _ _ true).1];omega⟩
    | lookup b w =>
      exact ⟨.query (verified ws w b).1 (ih ws).1,
        by simp only [execute,budget,(ih ws).2,(costs _ _ b).2];omega⟩

def online := execute .empty
theorem online_verified (cs : List Action) :
    History [] cs (online cs).1 ∧ (online cs).2 = budget cs :=
  execute_ok [] cs
#guard (online [.insert [1,2],.lookup true [1],.lookup false [1],.insert [1],.lookup true [1]]).1 ==
  [false,true,true]
end Hot100.P208

namespace Hot100.P155
-- Return chronological answers with the same operations as the cached
-- implementation, counting one bounded stack operation per transition.
def online (cs : List Cmd) :=
  let z := fast cs
  (z.1.2.reverse,z.2+4*z.1.2.length+2)
theorem count (s : State) (cs : List Cmd) :
    (drive step s cs).1.2.length ≤ s.2.length+cs.length := by
  induction cs generalizing s with
  | nil => simp [drive]
  | cons c cs ih =>
    have h := ih (step s c)
    cases c <;> simp only [drive,List.length_cons,step] at * <;> omega
theorem online_verified (cs : List Cmd) :
    (online cs).1 = (run cs).1.2.reverse ∧ (online cs).2 ≤ 5*cs.length+2 := by
  obtain ⟨h,c⟩ := verified cs
  have bound : (run cs).1.2.length ≤ cs.length := by
    simpa [run] using count ([],[]) cs
  simp only [online,h,c,encodeState];exact ⟨trivial,by omega⟩
#guard (online [.push 2,.push 1,.getMin,.pop,.getMin]).1 == [some 1,some 2]
end Hot100.P155
