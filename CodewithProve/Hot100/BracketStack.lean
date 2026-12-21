import CodewithProve.Hot100.StreamMedian
namespace Hot100.P32
open Slices P20
-- A stack holds the lengths of valid runs separated by unmatched characters.
-- Its head is the length of the longest valid prefix of the current suffix.
abbrev Stack := Nat × List (Char × Nat)
def mergeable (x y : Char) : Bool :=
  (x == '(' && y == ')') || (x == '[' && y == ']') || (x == '{' && y == '}')
theorem matchesPair (x y : Char) : mergeable x y = true ↔ Mate x y := by
  simp [mergeable,Mate,or_assoc]
def advance (x : Char) (s : Stack) : Stack :=
  match s.2 with
  | [] => (0,[(x,s.1)])
  | (y,k)::ys => if mergeable x y then (2+s.1+k,ys) else (0,(x,s.1)::s.2)

def parse : Text → Stack
  | [] => (0,[])
  | x::xs => advance x (parse xs)

inductive Pieces : Text → Stack → Prop where
  | one {u} : Valid u → Pieces u (u.length,[])
  | many {u y s n ys} : Valid u → Pieces s (n,ys) →
      Pieces (u++y::s) (u.length,(y,n)::ys)

theorem attach {u s n ys} (a : Valid u) (p : Pieces s (n,ys)) {x y} (m : Mate x y) :
    Pieces (x::(u++y::s)) (2+u.length+n,ys) := by
  cases p with
  | @one v b =>
    have e := @Pieces.one _ (Valid.nest m a b)
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using e
  | @many v c t k z b tail =>
    have e := Pieces.many (y:=c) (Valid.nest m a b) tail
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using e

theorem structure_ok (s : Text) : Pieces s (parse s) := by
  induction s with
  | nil => exact .one .nil
  | cons x xs ih =>
    rw [parse]
    generalize parse xs = z at *
    cases ih with
    | one h => exact .many .nil (.one h)
    | @many u y s n ys a b =>
      simp only [advance]
      split
      · exact attach a b ((matchesPair x y).mp (by assumption))
      · exact .many .nil (.many a b)

theorem pushChar {x y} (m : Mate x y) (z : Stack) :
    advance y z = (0,(y,z.1)::z.2) := by
  have no (c : Char) : mergeable y c = false := by
    rcases m with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> rfl
  unfold advance;split <;> simp_all only [Bool.false_eq_true,↓reduceIte]

theorem skipValid {u} (a : Valid u) (s : Text) :
    parse (u++s) = (u.length+(parse s).1,(parse s).2) := by
  induction a generalizing s with
  | nil => simp
  | @nest x y u v m _ _ left right =>
    simp only [List.cons_append,List.append_assoc,parse,left,right,pushChar m]
    simp [advance,(matchesPair x y).mpr m,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem longestPrefix (s : Text) :
    (∃ u : Text, u <+: s ∧ Valid u ∧ u.length = (parse s).1) ∧
    ∀ u : Text, u <+: s → Valid u → u.length ≤ (parse s).1 := by
  constructor
  · have p := structure_ok s
    generalize parse s = z at *
    cases p with
    | one h => exact ⟨_,List.prefix_rfl,h,rfl⟩
    | many h _ => exact ⟨_,List.prefix_append ..,h,rfl⟩
  · rintro u ⟨t,rfl⟩ h
    rw [skipValid h];simp

def linear : Text → Stack × Nat × Nat
  | [] => ((0,[]),0,3)
  | x::xs =>
    let r := linear xs
    let z := advance x r.1
    (z,max z.1 r.2.1,r.2.2+20)

theorem stack_verified (s : Text) :
    (linear s).1 = parse s ∧
    (∃ u : Text, u <:+: s ∧ Valid u ∧ u.length = (linear s).2.1) ∧
    (∀ u : Text, u <:+: s → Valid u → u.length ≤ (linear s).2.1) ∧
    (linear s).2.2 = 20*s.length+3 := by
  induction s with
  | nil => exact ⟨rfl,⟨[],List.infix_rfl,.nil,rfl⟩,by simp [linear],rfl⟩
  | cons x xs ih =>
    obtain ⟨eq,⟨v,t,hv,ev⟩,d,w⟩ := ih
    obtain ⟨⟨u,p,hu,eu⟩,b⟩ := longestPrefix (x::xs)
    simp only [linear,eq,← parse.eq_2,List.length_cons,w]
    refine ⟨trivial,?_,?_,by omega⟩
    · cases Nat.le_total (parse (x::xs)).1 (linear xs).2.1 with
      | inl k => exact ⟨v,List.infix_cons_iff.mpr (.inr t),hv,by omega⟩
      | inr k => exact ⟨u,p.isInfix,hu,by omega⟩
    · intro y m a
      rcases List.infix_cons_iff.mp m with r|r
      · exact Nat.le_trans (b y r a) (Nat.le_max_left ..)
      · exact Nat.le_trans (d y r a) (Nat.le_max_right ..)
#guard (linear ")()())".toList).2.1 == 4
#guard (linear "()(())".toList).2.1 == 6
end Hot100.P32
