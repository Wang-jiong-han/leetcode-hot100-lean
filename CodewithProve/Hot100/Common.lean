import CodewithProve.Hot100.GridPaths
namespace Hot100
open DP
abbrev TextAt := Nat → Char
-- Read-only random access, indexed from the right.
def lettersOf (s : TextAt) : Nat → List Char
  | 0 => []
  | n+1 => s n :: lettersOf s n
@[simp] theorem textLength (s : TextAt) (n : Nat) : (lettersOf s n).length = n := by
  induction n <;> simp_all [lettersOf]
def fromRight (a : Array Char) (i : Nat) := a[a.size-1-i]?.getD ' '
theorem decodeRight (a : Array Char) : lettersOf (fromRight a) a.size = a.toList := by
  have aux (i : Nat) (h : i ≤ a.size) :
      lettersOf (fromRight a) i = a.toList.drop (a.size-i) := by
    induction i with
    | zero => simp [lettersOf]
    | succ i ih =>
      have hi : a.size-(i+1) < a.toList.length := by simp; omega
      rw [lettersOf,ih (by omega),List.drop_eq_getElem_cons hi,
        show a.size-(i+1)+1 = a.size-i by omega]
      simp [fromRight,show a.size-1-i = a.size-(i+1) by omega,
        Array.getElem?_eq_getElem (by omega : a.size-(i+1) < a.size)]
  simpa using aux a.size (by omega)

namespace P1143
def opt : List Char → List Char → Nat
  | [],_ => 0
  | _::_,[] => 0
  | x::a,y::b => max (max (opt a (y::b)) (opt (x::a) b))
                     (if x = y then opt a b + 1 else 0)
termination_by a b => a.length+b.length

def Common (a b : List Char) (k : Nat) :=
  ∃ s : List Char, s.Sublist a ∧ s.Sublist b ∧ s.length = k

theorem attained (a b : List Char) : Common a b (opt a b) := by
  cases a with
  | nil => exact ⟨[],by simp [opt]⟩
  | cons x a =>
    cases b with
    | nil => exact ⟨[],by simp [opt]⟩
    | cons y b =>
      rw [opt]
      have choose (i j : Nat) (h : Common (x::a) (y::b) i) (k : Common (x::a) (y::b) j) :
          Common (x::a) (y::b) (max i j) := by
        rw [Nat.max_def];split <;> assumption
      apply choose
      · apply choose
        · obtain ⟨s,u,v,e⟩ := attained a (y::b)
          exact ⟨s,u.cons x,v,e⟩
        · obtain ⟨s,u,v,e⟩ := attained (x::a) b
          exact ⟨s,u,v.cons y,e⟩
      · split
        · subst y
          obtain ⟨s,u,v,e⟩ := attained a b
          exact ⟨x::s,u.cons_cons x,v.cons_cons x,by simp [e]⟩
        · exact ⟨[],by simp⟩
termination_by a.length+b.length
decreasing_by all_goals simp <;> omega

theorem upper (a b s : List Char) (ha : s.Sublist a) (hb : s.Sublist b) :
    s.length ≤ opt a b := by
  induction a generalizing b s with
  | nil => simp at ha; simp [ha]
  | cons x a ia =>
    induction b generalizing s with
    | nil => simp at hb; simp [hb]
    | cons y b ib =>
      rw [opt]
      rcases List.sublist_cons_iff.mp ha with h|⟨r,rfl,h⟩
      · have := ia (y::b) s h hb;omega
      rcases List.sublist_cons_iff.mp hb with k|⟨q,e,k⟩
      · have := ib (x::r) ha k;omega
      cases e
      have := ia b r h k
      simp;omega
def rule (a b : TextAt) : Rule
  | 0,_,_,_,_ => 0
  | _+1,0,_,_,_ => 0
  | i+1,j+1,u,l,d => max (max u l) (if a i = b j then d+1 else 0)

theorem law (a b : TextAt) : Law (rule a b) (fun i j => opt (lettersOf a i) (lettersOf b j)) := by
  constructor <;> intros <;> simp [rule,lettersOf,opt]

def fast (a b : Array Char) := DP.solve (rule (fromRight a) (fromRight b)) a.size b.size
theorem verified (a b : Array Char) :
    Common a.toList b.toList (fast a b).1 ∧
    (∀ s : List Char, s.Sublist a.toList → s.Sublist b.toList → s.length ≤ (fast a b).1) ∧
    (fast a b).2 = (a.size+1)*(20*b.size+16)-2 := by
  rw [fast,table _ _ (law ..)]
  simp only [decodeRight]
  exact ⟨attained ..,upper _ _,trivial⟩
#guard (fast "abcde".toList.toArray "ace".toList.toArray).1 == 3
end P1143
end Hot100
