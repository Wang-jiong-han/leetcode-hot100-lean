import CodewithProve.Hot100.Distinct
namespace Hot100.Stack
abbrev Pile (α : Type) := List (α × Nat)
variable {α : Type} (p : α → α → Bool)
def pop (v : α) : Pile α → Nat × Pile α × Nat
  | [] => (0,[],2)
  | (x,g)::s =>
    if p v x then
      let r := pop v s
      (g+r.1,r.2.1,r.2.2+7)
    else (0,(x,g)::s,4)
theorem charged (v : α) (s : Pile α) :
    (pop p v s).2.2+7*(pop p v s).2.1.length ≤ 7*s.length+4 := by
  induction s with
  | nil => simp [pop]
  | cons z s ih =>
    rcases z with ⟨x,g⟩
    rw [pop];split <;> simp only [List.length_cons] <;> omega

def Transitive := ∀ x y z, p x y = true → p y z = true → p x z = true
theorem compressed (tr : Transitive p) (v x : α) (h : p v x = true) (s : Pile α) :
    (pop p v s).1 = (pop p x s).1 + (pop p v (pop p x s).2.1).1 := by
  induction s with
  | nil => rfl
  | cons z s ih =>
    rcases z with ⟨y,g⟩
    by_cases e : p x y = true
    · have f := tr _ _ _ h e
      simp [pop,e,f];omega
    · have z : pop p x ((y,g)::s) = (0,(y,g)::s,4) := by simp [pop,e]
      rw [z];simp

def push (x : α) (s : Pile α) :=
  let z := pop p x s
  (x,z.1+1)::z.2.1

def span (x : α) (a : List α) := (a.takeWhile (p x)).length
def lens : List α → List Nat
  | [] => []
  | x::xs => span p x xs :: lens xs
@[simp] theorem length (a : List α) : (lens p a).length = a.length := by
  induction a <;> simp_all [lens]

def sweep : List α → Pile α × List Nat × Nat
  | [] => ([],[],2)
  | x::xs =>
    let r := sweep xs
    let z := pop p x r.1
    ((x,z.1+1)::z.2.1,z.1::r.2.1,r.2.2+z.2.2+8)

theorem spec (tr : Transitive p) (a : List α) :
    (∀ x, (pop p x (sweep p a).1).1 = span p x a) ∧
    (sweep p a).2.1 = lens p a ∧
    (sweep p a).2.2+7*(sweep p a).1.length ≤ 19*a.length+2 := by
  induction a with
  | nil => simp [sweep,span,lens,pop]
  | cons x xs ih =>
    obtain ⟨e,l,c⟩ := ih
    have u := charged p x (sweep p xs).1
    simp only [sweep,List.length_cons,lens]
    refine ⟨?_,by rw [e,l],by omega⟩
    intro v
    rw [pop]
    by_cases h : p v x = true
    · have z := compressed p tr _ _ h (sweep p xs).1
      rw [e] at z
      rw [ite_eq_left h]
      simp only [span,List.takeWhile_cons,h,↓reduceIte,List.length_cons] at z ⊢
      omega
    · simp [span,h]

end Hot100.Stack
namespace Hot100.P739
open Stack
def below (v x : Int) := decide (x ≤ v)
-- A missing warmer day is encoded as 0.
def result (n : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => (if x+1 < n then x+1 else 0) :: result (n-1) xs
def waits : List Int → List Nat
  | [] => []
  | x::xs =>
    let i := xs.findIdx (fun y => decide (x < y))
    (if i < xs.length then i+1 else 0)::waits xs
theorem waits_ok (a : List Int) : result a.length (lens below a) = waits a := by
  have first (x : Int) (xs : List Int) :
      span below x xs = xs.findIdx (fun y => decide (x < y)) := by
    unfold span below
    induction xs with
    | nil => simp
    | cons y ys ih =>
      rw [List.findIdx_cons,List.takeWhile_cons]
      by_cases h : x < y <;> simp [h] <;> grind
  induction a with
  | nil => rfl
  | cons x xs ih => simp [lens,result,waits,first,ih]
def fast (a : List Int) :=
  let r := sweep below a
  (result a.length r.2.1,r.2.2+10*a.length+4)
theorem verified (a : List Int) :
    (fast a).1 = waits a ∧ (fast a).2 ≤ 29*a.length+6 := by
  obtain ⟨_,e,c⟩ := spec below (by unfold Transitive below;simp;intros;omega) a
  simp only [fast,e,waits_ok];exact ⟨trivial,by omega⟩
#guard (fast [73,74,75,71,69,72,76,73]).1 == [1,1,4,2,1,1,0,0]
end Hot100.P739
