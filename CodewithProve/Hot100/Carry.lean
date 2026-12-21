import CodewithProve.Hot100.Lookups
namespace Hot100.P2
abbrev D := List Nat
def first (a : D) := a.headD 0
def Decimal (a : D) := ∀ x ∈ a, x < 10
-- Every nonempty proper suffix has positive value. A singleton zero is legal.
def Trim : D → Prop
  | [] => True
  | _::xs => (xs ≠ [] → 0 < number xs) ∧ Trim xs

theorem part (a : D) (ha : Decimal a) (ta : Trim a) :
    first a < 10 ∧ Decimal a.tail ∧ Trim a.tail ∧
    (a.tail ≠ [] → 0 < number a.tail) ∧ number a = first a + 10*number a.tail := by
  cases a with
  | nil => simp [first,Decimal,Trim,number]
  | cons x xs =>
    simp [Decimal] at ha
    exact ⟨ha.1,ha.2,ta.2,ta.1,rfl⟩

theorem shorter (a b : D) (h : a = [] → b ≠ []) :
    max a.tail.length b.tail.length + 1 = max a.length b.length := by
  cases a <;> cases b <;> simp_all <;> omega

def addCols (a b : D) (c : Nat) : D × Nat :=
  if a.isEmpty && b.isEmpty then (if c = 0 then [] else [c],5) else
    let v := first a + first b + c
    let r := addCols a.tail b.tail (v / 10)
    (v % 10 :: r.1,r.2+16)
termination_by max a.length b.length
decreasing_by simp at *; grind

theorem columns (a b : D) (c : Nat) (ha : Decimal a) (hb : Decimal b)
    (ta : Trim a) (tb : Trim b) (hc : c ≤ 1) :
    let r := addCols a b c
    number r.1 = number a + number b + c ∧ Decimal r.1 ∧ Trim r.1 ∧
    (r.1 = [] ↔ a = [] ∧ b = [] ∧ c = 0) ∧ r.2 = 16 * max a.length b.length + 5 := by
  rw [addCols]
  split
  · rename_i e
    simp at e
    rcases e with ⟨rfl,rfl⟩
    by_cases h : c = 0 <;> simp [h,number,Decimal,Trim] <;> omega
  · rename_i h
    simp at h
    obtain ⟨fa,da,ua,pa,ea⟩ := part a ha ta
    obtain ⟨fb,db,ub,pb,eb⟩ := part b hb tb
    let v := first a + first b + c
    obtain ⟨e,d,t,z,w⟩ := columns a.tail b.tail (v/10) da db ua ub (by unfold v; omega)
    have hp : (addCols a.tail b.tail (v/10)).1 ≠ [] →
        0 < number (addCols a.tail b.tail (v/10)).1 := by
      rw [e,Ne,z]
      grind
    have hn : max a.tail.length b.tail.length + 1 = max a.length b.length := by
      exact shorter a b h
    simp only [number,Trim,List.cons_ne_nil]
    refine ⟨?_,?_,⟨hp,t⟩,?_,?_⟩
    · rw [e]; unfold v; omega
    · simp [Decimal] at d ⊢
      exact ⟨by omega,d⟩
    · simp; exact fun ha hb _ => h ha hb
    · rw [w]; omega
termination_by max a.length b.length
decreasing_by
  have := shorter a b (by simp_all)
  omega

def fast (a b : D) := addCols a b 0
theorem verified (a b : D) (ha : Decimal a) (hb : Decimal b)
    (ta : Trim a) (tb : Trim b) (ne : a ≠ []) :
    number (fast a b).1 = number a + number b ∧ Decimal (fast a b).1 ∧
    Trim (fast a b).1 ∧ (fast a b).1 ≠ [] ∧ (fast a b).2 = 16 * max a.length b.length + 5 := by
  simpa [fast,ne] using columns a b 0 ha hb ta tb (by decide)
#guard (fast [9,9,9] [1]).1 == [0,0,0,1]
end Hot100.P2
