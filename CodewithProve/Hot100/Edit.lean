import CodewithProve.Hot100.Common
namespace Hot100.P72
open DP
abbrev S := List Char
-- A left-to-right alignment with insertions, deletions and substitutions.
inductive Align : S → S → Nat → Prop
  | nil : Align [] [] 0
  | delete {a b k} (x : Char) : Align a b k → Align (x::a) b (k+1)
  | insert {a b k} (y : Char) : Align a b k → Align a (y::b) (k+1)
  | pair {a b k} (x y : Char) : Align a b k → Align (x::a) (y::b) (k + if x = y then 0 else 1)

def opt : S → S → Nat
  | [],b => b.length
  | x::a,[] => a.length+1
  | x::a,y::b => min (min (opt a (y::b)+1) (opt (x::a) b+1))
                     (opt a b + if x = y then 0 else 1)
termination_by a b => a.length+b.length

theorem attained (a b : S) : Align a b (opt a b) := by
  induction a generalizing b with
  | nil =>
    induction b with
    | nil => rw [opt]; exact .nil
    | cons y b ih => rw [opt] at ih ⊢; exact .insert y ih
  | cons x a ia =>
    induction b with
    | nil =>
      have h := ia []
      have e : opt a [] = a.length := by cases a <;> simp [opt]
      rw [e] at h
      rw [opt];exact .delete x h
    | cons y b ib =>
      rw [opt]
      have combine (i j : Nat) (hi : Align (x::a) (y::b) i) (hj : Align (x::a) (y::b) j) :
          Align (x::a) (y::b) (min i j) := by
        rw [Nat.min_def]; split <;> assumption
      exact combine _ _ (combine _ _ (.delete x (ia _)) (.insert y ib)) (.pair x y (ia _))

theorem optimal {a b : S} {k : Nat} (h : Align a b k) : opt a b ≤ k := by
  induction h with
  | nil => simp [opt]
  | @delete a b k x _ ih =>
    cases b with
    | nil => cases a <;> simp [opt] at * <;> omega
    | cons => rw [opt]; omega
  | @insert a b k y _ ih =>
    cases a with
    | nil => simp [opt] at *;omega
    | cons => rw [opt];omega
  | pair => rw [opt];omega

def rule (a b : TextAt) : Rule
  | 0,j,_,_,_ => j
  | i+1,0,_,_,_ => i+1
  | i+1,j+1,u,l,d => min (min (u+1) (l+1)) (d + if a i = b j then 0 else 1)

theorem law (a b : TextAt) : Law (rule a b) (fun i j => opt (lettersOf a i) (lettersOf b j)) := by
  constructor <;> intros <;> simp [rule,lettersOf,opt]
def fast (a b : Array Char) := DP.solve (rule (fromRight a) (fromRight b)) a.size b.size
theorem verified (a b : Array Char) :
    Align a.toList b.toList (fast a b).1 ∧
    (∀ k, Align a.toList b.toList k → (fast a b).1 ≤ k) ∧
    (fast a b).2 = (a.size+1)*(20*b.size+16)-2 := by
  rw [fast,table _ _ (law ..)]
  simp only [decodeRight]
  exact ⟨attained ..,fun _ => optimal,trivial⟩
#guard (fast "horse".toList.toArray "ros".toList.toArray).1 == 3
end Hot100.P72
