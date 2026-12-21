import CodewithProve.Hot100.Labels
namespace Hot100.P394
abbrev Word := List Char
def number (k : Nat) (c : Char) := k*10+(c.toNat-'0'.toNat)
def copies (k : Nat) (s : Word) := (List.replicate k s).flatten
theorem copies_len (k : Nat) (s : Word) : (copies k s).length = k*s.length := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    unfold copies at *
    rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,Nat.succ_mul];omega

inductive Encodes : Word → Word → Prop
  | empty : Encodes [] []
  | letter {s t} (c : Char) : c.isDigit = false → c ≠ '[' → c ≠ ']' →
      Encodes s t → Encodes (c::s) (c::t)
  | group {ds u v s t} (k : Nat) : (∀ c ∈ ds, c.isDigit = true) →
      ds.foldl number 0 = k → 0 < k → v ≠ [] → Encodes u v → Encodes s t →
      Encodes (ds ++ '[' :: (u ++ ']'::s)) (copies k v ++ t)

structure Frame where
  stack : List (Word × Nat)
  text : Word
  k : Nat

def action (f : Frame) (c : Char) : Frame × Nat :=
  if c.isDigit then (⟨f.stack,f.text,number f.k c⟩,12)
  else if c = '[' then (⟨(f.text,f.k)::f.stack,[],0⟩,12)
  else if c = ']' then
    let p := f.stack.headD ([],0)
    let w := copies p.2 f.text
    (⟨f.stack.tail,p.1++w,0⟩,12+8*(p.1.length+w.length+p.2))
  else (⟨f.stack,f.text++[c],0⟩,12+5*f.text.length)

def parse (f : Frame) : Word → Frame × Nat
  | [] => (f,0)
  | c::cs =>
    let r := action f c
    let z := parse r.1 cs
    (z.1,r.2+z.2)
theorem append (f : Frame) (s t : Word) :
    parse f (s++t) = ((parse (parse f s).1 t).1,(parse f s).2+(parse (parse f s).1 t).2) := by
  induction s generalizing f <;> simp_all [parse,Nat.add_assoc]

theorem digits (ds : Word) (h : ∀ c ∈ ds, c.isDigit = true) (st : List (Word × Nat))
    (a : Word) (k : Nat) :
    parse ⟨st,a,k⟩ ds = (⟨st,a,ds.foldl number k⟩,ds.length*12) := by
  induction ds generalizing k with
  | nil => simp [parse]
  | cons c ds ih =>
    simp only [parse,action,h c (by simp),↓reduceIte,ih (fun y hy => h y (by simp [hy])),
      List.foldl_cons,List.length_cons]
    congr 1;omega

def unit (limit : Nat) := 20+24*limit
theorem decode {s t : Word} (h : Encodes s t) (st : List (Word × Nat)) (a : Word) (limit : Nat)
    (enough : a.length+t.length ≤ limit) :
    (parse ⟨st,a,0⟩ s).1 = ⟨st,a++t,0⟩ ∧
    (parse ⟨st,a,0⟩ s).2 ≤ s.length*unit limit := by
  have fee : unit limit = 20+24*limit := rfl
  induction h generalizing st a with
  | empty => simp [parse]
  | @letter s t c hd ho hc _ ih =>
    simp only [List.length_cons] at enough
    obtain ⟨e,w⟩ := ih st (a++[c]) (by simp;omega)
    simp only [parse,action,hd,ho,hc,Bool.false_eq_true,↓reduceIte,e,List.append_assoc,
      List.singleton_append,List.length_cons,Nat.succ_mul s.length]
    exact ⟨trivial,by omega⟩
  | @group ds u v s t k hd hn pos ne _ _ iu it =>
    rw [List.length_append] at enough
    have len := copies_len k v
    have vl := List.length_pos_iff.mpr ne
    have kl := Nat.le_mul_of_pos_right k vl
    have vk : v.length ≤ k*v.length := by rw [Nat.mul_comm];exact Nat.le_mul_of_pos_right _ pos
    obtain ⟨eu,wu⟩ := iu ((a,k)::st) [] (by simp;omega)
    obtain ⟨et,wt⟩ := it st (a++copies k v) (by simp;omega)
    have d := Nat.mul_le_mul_left ds.length (by omega : 12 ≤ unit limit)
    rw [append,digits ds hd,hn]
    simp only [parse,append,action,show '['.isDigit = false by decide,
      show ']'.isDigit = false by decide,show ']' ≠ '[' by decide,
      Bool.false_eq_true,↓reduceIte,eu,List.nil_append,List.headD_cons,List.tail_cons,et,
      List.append_assoc,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    exact ⟨trivial,by omega⟩

def fast (s : Word) :=
  let z := parse ⟨[],[],0⟩ s
  (z.1.text,z.2+2)
theorem verified (s t : Word) (h : Encodes s t) :
    (fast s).1 = t ∧ (fast s).2 ≤ s.length*(20+24*t.length)+2 := by
  obtain ⟨e,w⟩ := decode h [] [] t.length (by simp)
  simp only [fast,e,List.nil_append]
  exact ⟨trivial,Nat.add_le_add_right w 2⟩
#guard (fast "3[a2[c]]".toList).1 == "accaccacc".toList
end Hot100.P394
