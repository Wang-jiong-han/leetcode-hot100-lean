import CodewithProve.Hot100.Explore
namespace Hot100
open Explore
namespace P39
def search (a : List Nat) : Search (Nat × Nat) Nat where
  done u := u.1 == 0
  choices u := a.filter fun x => decide (u.2 ≤ x ∧ x ≤ u.1)
  next u x := (u.1-x,x)
  charge _ := 14*a.length+8

def Legal (a : List Nat) (t l : Nat) (s : List Nat) :=
  s.sum = t ∧ (∀ x ∈ s, x ∈ a ∧ l ≤ x) ∧ s.Pairwise (· ≤ ·)
theorem language (a : List Nat) (t l : Nat) (s : List Nat) (pos : ∀ x ∈ a, 0 < x) :
    accepts (search a) (t,l) s ↔ Legal a t l s := by
  induction s generalizing t l with
  | nil => simp [accepts,search,Legal];grind
  | cons x xs ih =>
    rw [accepts,show (search a).next (t,l) x = (t-x,x) from rfl,ih]
    simp only [Legal,search,List.mem_filter,decide_eq_true_eq,List.pairwise_cons,
      List.sum_cons,List.mem_cons,beq_eq_false_iff_ne]
    grind

theorem atMost (a : List Nat) (t l : Nat) (s : List Nat) (pos : ∀ x ∈ a, 0 < x)
    (h : Legal a t l s) : s.length ≤ t := by
  have small (u : List Nat) (ok : ∀ x ∈ u, 0 < x) : u.length ≤ u.sum := by
    induction u with
    | nil => simp
    | cons x xs ih =>
      have := ok x (by simp)
      have := ih (fun y hy => ok y (by simp [hy]))
      simp;omega
  rw [← h.1]
  exact small s (fun x hx => pos x (h.2.1 x hx).1)

def fast (a : List Nat) (t : Nat) := tree (search a) (t,1) t
theorem verified (a : List Nat) (t : Nat) (pos : ∀ x ∈ a, 0 < x) (hd : a.Nodup) :
    (fast a t).Nodup ∧
    (∀ s, s ∈ fast a t ↔ Legal a t 1 s) ∧
    work (search a) (t,1) t ≤ (2*(14*a.length+8)+8*t)*(max 2 a.length)^t := by
  have b := bound (search a) (t,1) t (max 2 a.length) (14*a.length+8)
    (by omega) (fun _ => Nat.le_refl _) (fun _ => Nat.le_trans (List.length_filter_le ..) (by omega))
  refine ⟨unique _ _ _ (fun _ => hd.filter _),?_,by omega⟩
  intro s;rw [fast,members,language _ _ _ _ pos]
  exact ⟨And.right,fun h => ⟨atMost _ _ _ _ pos h,h⟩⟩
#guard (fast [2,3,6,7] 7).length == 2
end P39

namespace P22
abbrev State := Nat × Option (List Char)
def search : Search State Char where
  done u := u.1 == 0 && u.2 == some []
  choices u := if u.1 = 0 ∨ u.2 = none then [] else ['(',')']
  next u x := (u.1-1,P20.step u.2 x)
  charge _ := 30

theorem language (n : Nat) (s : Option (List Char)) (xs : List Char) :
    accepts search (n,s) xs ↔ xs.length = n ∧ (∀ x ∈ xs, x = '(' ∨ x = ')') ∧
      (drive P20.step s xs).1 = some [] := by
  induction xs generalizing n s with
  | nil => simp [accepts,search,drive];grind
  | cons x xs ih =>
    rw [accepts,show search.next (n,s) x = (n-1,P20.step s x) from rfl,ih]
    cases n with
    | zero => simp [search]
    | succ n =>
      cases s with
      | none => simp [search,P20.failed]
      | some s => simp [search,drive];grind

def fast (n : Nat) := tree search (2*n,some []) (2*n)
theorem verified (n : Nat) :
    (fast n).Nodup ∧ (∀ s, s ∈ fast n ↔ s.length = 2*n ∧
      (∀ c ∈ s, c = '(' ∨ c = ')') ∧ P20.Valid s) ∧
    work search (2*n,some []) (2*n) ≤ (60+8*(2*n))*2^(2*n) := by
  have choices (u : State) : (search.choices u).Nodup ∧ (search.choices u).length ≤ 2 := by
    simp only [search];split <;> decide
  have b := bound search (2*n,some []) (2*n) 2 30 (by decide)
    (fun _ => Nat.le_refl _) (fun u => (choices u).2)
  rw [show (2:Nat)*30 = 60 by decide] at b
  refine ⟨unique _ _ _ (fun u => (choices u).1),?_,by omega⟩
  intro x
  rw [fast,members,language,← P20.grammar]
  simp only [P20.answer,P20.run,beq_iff_eq]
  grind
#guard (fast 3).length == 5
end P22
end Hot100
