import CodewithProve.Hot100.Patience
namespace Hot100.Slices
abbrev Text := List Char
abbrev Flags := List Bool
def Row (P : Text → Prop) (s : Text) (l : Flags) :=
  l.length = s.length+1 ∧ ∀ i ≤ s.length, l[i]? = some true ↔ P (s.take i)

-- One plus the final set index, or zero when no bit is set.
def last : Flags → Nat
  | [] => 0
  | b::bs =>
    let i := last bs
    if b || i > 0 then i+1 else 0

theorem last_ok (a : Flags) :
    (last a ≠ 0 → a[last a-1]? = some true) ∧
    ∀ i, a[i]? = some true → i < last a := by
  induction a with
  | nil => simp [last]
  | cons b bs ih =>
    rw [last]
    split
    · rename_i h
      constructor
      · intro _
        by_cases he : last bs = 0
        · simp [he] at h ⊢;exact h
        · rw [Nat.add_sub_cancel,show last bs = last bs-1+1 by omega,List.getElem?_cons_succ]
          exact ih.1 he
      · intro i hi
        cases i with
        | zero => omega
        | succ i => exact Nat.succ_lt_succ (ih.2 i hi)
    · rename_i h
      simp at h
      refine ⟨by simp,?_⟩
      intro i hi
      cases i with
      | zero => simp [h.1] at hi
      | succ i => have := ih.2 i hi;omega

theorem prefixBest {P : Text → Prop} (empty : P []) {s : Text} {r : Flags} (h : Row P s r) :
    let k := last r-1
    k ≤ s.length ∧ P (s.take k) ∧ ∀ p : Text, p <+: s → P p → p.length ≤ k := by
  obtain ⟨a,b⟩ := last_ok r
  have pos := b 0 ((h.2 0 (by omega)).mpr empty)
  have v := a (by omega)
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp v
  have hk : last r - 1 ≤ s.length := by rw [h.1] at lt;omega
  refine ⟨hk,(h.2 _ hk).mp v,?_⟩
  intro p hp pp
  have := b _ ((h.2 _ hp.length_le).mpr (by rw [← List.prefix_iff_eq_take.mp hp];exact pp))
  omega

abbrev Update := Char → Text → Flags → Flags
structure Answer where
  row : Flags
  word : Text
  len : Nat
  time : Nat

def search (step : Update) : Text → Answer
  | [] => ⟨[true],[],0,3⟩
  | x::xs =>
    let r := search step xs
    let row := step x xs r.row
    let k := last row - 1
    let fee := 50*xs.length+50
    if r.len < k then ⟨row,(x::xs).take k,k,r.time+fee⟩
    else ⟨row,r.word,r.len,r.time+fee⟩

def Best (P : Text → Prop) (s : Text) (z : Answer) :=
  z.word <:+: s ∧ P z.word ∧ z.word.length = z.len ∧
  ∀ p : Text, p <:+: s → P p → p.length ≤ z.len
theorem search_ok (P : Text → Prop) (empty : P []) (step : Update)
    (ok : ∀ x s r, Row P s r → Row P (x::s) (step x s r)) (s : Text) :
    let z := search step s
    Row P s z.row ∧ Best P s z ∧ z.time = 25*(s.length*(s.length+1))+3 := by
  induction s with
  | nil => simp [search,Row,Best,empty]
  | cons x xs ih =>
    obtain ⟨hr,⟨sub,p,l,u⟩,w⟩ := ih
    have nr := ok x xs _ hr
    obtain ⟨len,val,b⟩ := prefixBest empty nr
    let k := last (step x xs (search step xs).row)-1
    have dom (y : Text) (hy : y <:+: x::xs) (py : P y) :
        y.length ≤ k ∨ y.length ≤ (search step xs).len :=
      (List.infix_cons_iff.mp hy).imp (fun h => b y h py) (fun h => u y h py)
    have time : (search step xs).time + (50*xs.length+50) =
        25*((x::xs).length*((x::xs).length+1))+3 := by
      rw [List.length_cons,Nat.add_mul xs.length 1,Nat.one_mul,Nat.mul_add xs.length (xs.length+1),
        Nat.mul_one];omega
    rw [search];simp only
    split
    · exact ⟨nr,⟨(List.take_prefix ..).isInfix,val,
        by rw [List.length_take,Nat.min_eq_left len],fun y hy py => by
          have := dom y hy py;unfold k at this;simp only;omega⟩,time⟩
    · exact ⟨nr,⟨List.infix_cons_iff.mpr (.inr sub),p,l,fun y hy py => by
        have := dom y hy py;unfold k at this;simp only;omega⟩,time⟩
end Hot100.Slices
