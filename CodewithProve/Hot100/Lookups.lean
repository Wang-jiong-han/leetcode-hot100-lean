import CodewithProve.Hot100.Sequences
namespace Hot100
namespace P1

def PairAt (a : AtKey) (n : Nat) (t : Int) (i j : Nat) :=
  i < j ∧ j < n ∧ a i + a j = t

def Seen (a : AtKey) (k : Nat) (m : Counts) :=
  ∀ v, match m[v]? with
    | some i => i < k ∧ a i = v
    | none => ∀ i < k, a i ≠ v

theorem record (a : AtKey) (k : Nat) (m : Counts) (h : Seen a k m) :
    Seen a (k+1) (m.insert (a k) k) := by
  intro v
  rw [Std.HashMap.getElem?_insert]
  by_cases he : a k = v
  · simp [he]
  · have hv := h v
    simp only [beq_iff_eq,he,↓reduceIte]
    cases e : m[v]? <;> simp [e] at hv ⊢ <;> grind

def seekPair (a : AtKey) (t : Int) (k : Nat) (m : Counts) :
    Nat → Option (Nat × Nat) × Nat
  | 0 => (none,2)
  | n+1 =>
    match m[t-a k]? with
    | some i => (some (i,k),12)
    | none =>
      let r := seekPair a t (k+1) (m.insert (a k) k) n
      (r.1,r.2+12)

def Meets (a : AtKey) (n : Nat) (t : Int) : Option (Nat × Nat) → Prop
  | some (i,j) => PairAt a n t i j
  | none => ∀ i j, ¬PairAt a n t i j

theorem seek_ok (a : AtKey) (t : Int) (k : Nat) (m : Counts) (n : Nat)
    (h : Seen a k m) (miss : ∀ i j, ¬PairAt a k t i j) :
    Meets a (k+n) t (seekPair a t k m n).1 ∧ (seekPair a t k m n).2 ≤ 12*n+2 := by
  induction n generalizing k m with
  | zero => exact ⟨miss,by simp [seekPair]⟩
  | succ n ih =>
    have hv := h (t-a k)
    cases e : m[t-a k]? with
    | some i =>
      simp [e] at hv
      simp [seekPair,e,Meets,PairAt]; omega
    | none =>
      simp [e] at hv
      have hm : ∀ i j, ¬ PairAt a (k+1) t i j := by
        unfold PairAt at *
        intro i j hh
        by_cases hj : j = k
        · subst j; have := hv i (by omega); omega
        · exact miss i j (by omega)
      obtain ⟨p,b⟩ := ih _ _ (record a k m h) hm
      rw [show k+1+n = k+(n+1) by omega] at p
      simp only [seekPair,e]
      exact ⟨p,by omega⟩

def fast (a : AtKey) (n : Nat) (t : Int) := seekPair a t 0 ∅ n
theorem verified (a : AtKey) (n : Nat) (t : Int) :
    Meets a n t (fast a n t).1 ∧ (fast a n t).2 ≤ 12*n+2 := by
  simpa [fast] using seek_ok a t 0 ∅ n (by intro v; simp) (by simp [PairAt])
#guard (fast (fun i => [2,7,11,15].getD i 0) 4 9).1 == some (0,1)
end P1

namespace P155
abbrev Cache := List (Int × Int)
def least (s : Cache) := s.head?.map Prod.snd
def save (x : Int) (s : Cache) := (x,(least s).elim x (min x))::s
def pack : List Int → Cache
  | [] => []
  | x::xs => save x (pack xs)
theorem smallest (s : List Int) : least (pack s) = s.min? := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    change some ((least (pack xs)).elim x (min x)) = _
    rw [ih,List.min?_cons]
abbrev Cached := Cache × List (Option Int)
def encodeState (s : State) : Cached := (pack s.1,s.2)
def update (s : Cached) : Cmd → Cached
  | .push v => (save v s.1,s.2)
  | .pop => (s.1.tail,s.2)
  | .top => (s.1,(s.1.head?.map Prod.fst)::s.2)
  | .getMin => (s.1,least s.1::s.2)

theorem commute (s : State) (c : Cmd) :
    update (encodeState s) c = encodeState (step s c) := by
  rcases s with ⟨s,out⟩
  cases c with
  | getMin => simp [step,update,encodeState,smallest]
  | _ => cases s <;> rfl

theorem simulation (s : State) (cs : List Cmd) :
    (drive update (encodeState s) cs).1 = encodeState (drive step s cs).1 := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => simp only [drive,commute,ih]

def fast (cs : List Cmd) := drive update ([],[]) cs
theorem verified (cs : List Cmd) :
    (fast cs).1 = encodeState (run cs).1 ∧ (fast cs).2 = cs.length :=
  ⟨simulation ([],[]) cs,commands ..⟩
#guard (fast [.push 2,.push 1,.getMin,.pop,.getMin]).1.2 == [some 2,some 1]
end P155

theorem P20.verified (xs : List Char) :
    (P20.answer xs = true ↔ P20.Valid xs) ∧ (P20.run xs).2 = xs.length :=
  ⟨P20.grammar xs,P20.cost xs⟩
end Hot100
