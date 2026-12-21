import CodewithProve.Hot100.Invariants
namespace Hot100.P20

def Mate (a b : Char) :=
  (a = '(' ∧ b = ')') ∨ (a = '[' ∧ b = ']') ∨ (a = '{' ∧ b = '}')

-- Grammar S ::= ε | (S)S | [S]S | {S}S
inductive Valid : List Char → Prop where
  | nil : Valid []
  | nest {a b u v} : Mate a b → Valid u → Valid v → Valid (a :: (u ++ b::v))

def Closer (c : Char) := c = ')' ∨ c = ']' ∨ c = '}'

theorem push (a b : Char) (pair : Mate a b) (s : List Char) :
    step (some s) a = some (b::s) := by
  rcases pair with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> rfl

theorem close (c : Char) (h : Closer c) (s : List Char) :
    step (some (c::s)) c = some s := by
  rcases h with rfl | rfl | rfl <;> rfl

theorem consume {xs : List Char} (h : Valid xs) (s tail : List Char) :
    (drive step (some s) (xs ++ tail)).1 = (drive step (some s) tail).1 := by
  induction h generalizing s tail with
  | nil => rfl
  | @nest a b u v p _ _ iu iv =>
    have hb : Closer b := by unfold Mate at p; unfold Closer; grind
    rw [List.cons_append,List.append_assoc,List.cons_append]
    simp only [drive,push a b p,iu,close b hb,iv]

-- Completes s xs splits xs into balanced substrings separated by the
-- expected closing symbols on s. This is defined solely by the grammar.
def Completes : List Char → List Char → Prop
  | [],xs => Valid xs
  | c::s,xs => ∃ u v, xs = u ++ c::v ∧ Valid u ∧ Completes s v

theorem prepend (a b : Char) (p : Mate a b) (s xs : List Char)
    (h : Completes (b::s) xs) : Completes s (a::xs) := by
  obtain ⟨u,v,rfl,hu,hv⟩ := h
  cases s with
  | nil => exact Valid.nest p hu hv
  | cons c s =>
    obtain ⟨w,r,rfl,hw,hr⟩ := hv
    refine ⟨a::(u++b::w),r,by simp,Valid.nest p hu hw,hr⟩

theorem failed (xs : List Char) : (drive step none xs).1 = none := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    have : step none c = none := rfl
    simp only [drive,this,ih]

theorem sound (xs s : List Char) (h : (drive step (some s) xs).1 = some []) :
    Completes s xs := by
  induction xs generalizing s with
  | nil =>
    simp [drive] at h
    subst s
    exact Valid.nil
  | cons c cs ih =>
    simp only [drive] at h
    by_cases hp : ∃ b, Mate c b
    · obtain ⟨b,hb⟩ := hp
      rw [push c b hb] at h
      exact prepend c b hb s cs (ih _ h)
    · have hstep : step (some s) c =
          (if s.head? == some c then some s.tail else none) := by
        have ha : c ≠ '(' := fun e => hp ⟨')',.inl ⟨e,rfl⟩⟩
        have hb : c ≠ '[' := fun e => hp ⟨']',.inr (.inl ⟨e,rfl⟩)⟩
        have hc : c ≠ '{' := fun e => hp ⟨'}',.inr (.inr ⟨e,rfl⟩)⟩
        simp [step]
      rw [hstep] at h
      split at h
      · rename_i eq
        cases s with
        | nil => simp at eq
        | cons d ds =>
          simp at eq
          subst d
          exact ⟨[],cs,rfl,Valid.nil,ih _ h⟩
      · rw [failed] at h
        contradiction

theorem grammar (xs : List Char) : answer xs = true ↔ Valid xs := by
  simp only [answer,run,beq_iff_eq]
  exact ⟨sound xs [],fun h => by simpa [drive] using consume h [] []⟩

-- One unknown bit per pair. A one replaces a closing parenthesis by
-- another opening one. The oracle decides rejection, so the all-zero
-- trace is the valid string and every one-bit perturbation is invalid.
def encode (xs : List Int) :=
  xs.flatMap fun x => ['(', if x == 0 then ')' else '(']

def weight (c : Char) : Int :=
  if c == '(' || c == '[' || c == '{' then 1 else -1

theorem valid_sum {xs : List Char} (h : Valid xs) : (xs.map weight).sum = 0 := by
  induction h with
  | nil => rfl
  | @nest a b u v hp _ _ hu hv =>
    have pair : weight a + weight b = 0 := by
      rcases hp with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide
    simp [hu,hv,pair]

theorem all_zero (xs : List Int) (h : ∀ x ∈ xs, x = 0) : Valid (encode xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [h x (by simp)]
    exact Valid.nest (u := []) (v := encode xs) (a := '(') (b := ')')
      (.inl ⟨rfl,rfl⟩) .nil (ih (fun y hy => h y (by simp [hy])))

theorem encoded_sum (xs : List Int) :
    ((encode xs).map weight).sum = 2 * Int.ofNat (xs.filter (· != 0)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold encode at *
    simp only [beq_iff_eq,Int.ofNat_eq_natCast] at ih
    by_cases hx : x = 0 <;>
      simp [hx,ih,show weight '(' = 1 by decide,show weight ')' = -1 by decide] <;> omega

end Hot100.P20
namespace Hot100
open ThreeSum.DecisionLowerBound Probe P20
theorem P20.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, evaluate t x = true ↔ ¬ Valid (encode (List.ofFn x))) : n ≤ q := by
  apply probe_positive t _ ok
  · exact fun h => h (all_zero _ (by simp [List.mem_ofFn,base]))
  · intro p hp
    have h := valid_sum hp
    rw [encoded_sum,Int.ofNat_eq_natCast] at h
    have hm : (1 : Int) ∈ (List.ofFn (spike p)).filter (· != 0) :=
      List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨p,by simp [spike]⟩,by decide⟩
    have := List.length_pos_of_mem hm
    omega
end Hot100
