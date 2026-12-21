import CodewithProve.Hot100.Twin
namespace Hot100.P295
open Leftist
-- On empty input return zero. Otherwise the partition describes the central
-- order statistic (odd), or the two adjacent central statistics (even).
def Answer (a : List Int) (y : Int) :=
  (a = [] ∧ y = 0) ∨
  ∃ l r : List Int, (l++r).Perm a ∧ cross l r ∧
    ((l.length = r.length+1 ∧ ∃ x, l.max? = some x ∧ y = x+x) ∨
     (l.length = r.length ∧ ∃ x z, l.max? = some x ∧ r.min? = some z ∧ y = x+z))

def read2 (l r : H) (odd : Bool) : Int := top l + if odd then top l else top r
theorem read_ok {a l r odd} (u : Model a l r odd) : Answer a (read2 l r odd) := by
  have len := u.len
  by_cases h : (vals l).length = 0
  · have hr : (vals r).length = 0 := by omega
    have hp := u.perm.length_eq
    rw [List.length_append,h,hr] at hp
    left;refine ⟨List.eq_nil_of_length_eq_zero hp.symm,?_⟩
    cases l <;> cases r <;> simp_all [vals,read2,top] <;> omega
  obtain ⟨hl,gl⟩ := extremum u.lo (by omega)
  have mx : (vals l).max? = some (top l) :=
    List.max?_eq_some_iff.mpr ⟨hl,fun x hx => by simpa [key] using gl x hx⟩
  right;refine ⟨_,_,u.perm,u.sep,?_⟩
  cases odd with
  | true => exact .inl ⟨len,_,mx,rfl⟩
  | false =>
    simp only [Bool.toNat_false,Nat.add_zero] at len
    obtain ⟨hr,gr⟩ := extremum u.hi (by omega)
    exact .inr ⟨len,_,_,mx,List.min?_eq_some_iff.mpr ⟨hr,gr⟩,rfl⟩

inductive Results : List Int → List Cmd → List Int → Prop where
  | done (a) : Results a [] []
  | insert {a x cs ys} : Results (x::a) cs ys → Results a (.add x::cs) ys
  | query {a y cs ys} : Answer a y → Results a cs ys → Results a (.median::cs) (y::ys)

def process (l r : H) (odd : Bool) : List Cmd → List Int × Nat
  | [] => ([],2)
  | .median::cs =>
    let z := process l r odd cs
    (read2 l r odd::z.1,z.2+9)
  | .add x::cs =>
    let t := add x l r odd
    let z := process t.1 t.2.1 (!odd) cs
    (z.1,z.2+t.2.2+6)

def budget (n : Nat) : List Cmd → Nat
  | [] => 2
  | .median::cs => budget n cs+9
  | .add _::cs => budget n cs+140*n.log2+194

theorem process_ok {n a l r odd} (cs : List Cmd) (u : Model a l r odd)
    (lim : a.length+cs.length ≤ n) :
    Results a cs (process l r odd cs).1 ∧ (process l r odd cs).2 ≤ budget n cs := by
  induction cs generalizing a l r odd with
  | nil => exact ⟨.done _,Nat.le_refl _⟩
  | cons c cs ih =>
    rw [List.length_cons] at lim
    cases c with
    | median =>
      obtain ⟨o,t⟩ := ih u (by omega)
      exact ⟨.query (read_ok u) o,by simp only [process,budget];omega⟩
    | add x =>
      obtain ⟨v,m⟩ := add_ok (n:=n) x u (by omega)
      obtain ⟨o,t⟩ := ih v (by rw [List.length_cons];omega)
      exact ⟨.insert o,by simp only [process,budget];omega⟩

def fast := process .nil .nil false
theorem verified (cs : List Cmd) :
    Results [] cs (fast cs).1 ∧ (fast cs).2 ≤ budget cs.length cs :=
  process_ok cs ⟨trivial,trivial,.refl _,by simp [cross,vals],rfl⟩ (by simp)
#guard (fast [.add 1,.add 2,.median,.add 3,.median]).1 == [3,4]
#guard (fast [.add (-4),.add 3,.add (-4),.median,.add 3,.median]).1 == [-8,-1]
end Hot100.P295
