import Std

/- One tick is one call to the transition. These are counts of calls,
   independent of the work inside the callback or constructing its input. -/
namespace Hot100

def scan (f : α → β → β) (z : β) : List α → β × Nat
  | [] => (z, 0)
  | x :: xs =>
    let r := scan f z xs
    (f x r.1, r.2 + 1)

theorem ticks (f : α → β → β) (z : β) (xs : List α) :
    (scan f z xs).2 = xs.length := by
  induction xs <;> simp_all [scan]

theorem scan_fold (f : α → β → β) (z : β) (xs : List α) :
    (scan f z xs).1 = xs.foldr f z := by
  induction xs <;> simp_all [scan]

def choose (p : α → Bool) (key : α → Int) (x : α) (r : Option α) :=
  if p x then
    match r with
    | none => some x
    | some y => if key x ≥ key y then some x else r
  else r

def Best (xs : List α) (p : α → Bool) (key : α → Int) : Option α → Prop
  | none => ∀ x ∈ xs, p x ≠ true
  | some y => y ∈ xs ∧ p y = true ∧ ∀ x ∈ xs, p x = true → key x ≤ key y

theorem optimum (xs : List α) (p : α → Bool) (key : α → Int) :
    Best xs p key (scan (choose p key) none xs).1 := by
  induction xs with
  | nil => simp [scan, Best]
  | cons a xs ih =>
    simp only [scan]
    cases h : (scan (choose p key) none xs).1 with
    | none =>
      rw [h] at ih
      simp only [Best] at ih
      by_cases ha : p a = true
      · simp [choose, ha, Best]
        exact fun x hx hp => False.elim (ih x hx hp)
      · simp [choose, ha, Best]; simpa using ih
    | some b =>
      rw [h] at ih
      obtain ⟨hb, hp, hm⟩ := ih
      by_cases ha : p a = true
      · by_cases hk : key b ≤ key a
        · simp [choose, ha, hk, Best]
          exact fun x hx hpx => Int.le_trans (hm x hx hpx) hk
        · simp [choose, ha, hk, Best, hb, hp]; exact ⟨by omega, hm⟩
      · simp [choose, ha, Best, hb, hp]; exact hm

def keep (p : α → Bool) (x : α) (r : List α) := if p x then x :: r else r

theorem selectAll (xs : List α) (p : α → Bool) :
    (scan (keep p) [] xs).1 = xs.filter p := by
  induction xs <;> simp_all [scan, keep, List.filter_cons]

def emit (f : α → β) (x : α) (r : List β) := f x :: r

theorem tabulate (xs : List α) (f : α → β) :
    (scan (emit f) [] xs).1 = xs.map f := by
  induction xs <;> simp_all [scan, emit]

def test (p : α → Bool) (x : α) (r : Bool) := p x || r

theorem exists_iff (xs : List α) (p : α → Bool) :
    (scan (test p) false xs).1 = true ↔ ∃ x ∈ xs, p x = true := by
  induction xs <;> simp_all [scan, test]

def tally (p : α → Bool) (x : α) (r : Nat) := if p x then r+1 else r

theorem count (xs : List α) (p : α → Bool) :
    (scan (tally p) 0 xs).1 = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [scan, tally, h, ih]

def pairs (n : Nat) := (List.range n).flatMap fun i => (List.range n).map (i, ·)
def words (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => alphabet.flatMap fun x => (words alphabet n).map (x :: ·)
def subsets : List α → List (List α)
  | [] => [[]]
  | x :: xs => let r := subsets xs; r ++ r.map (x :: ·)

theorem length_flat {f : α → List β} {k : Nat} (xs : List α)
    (h : ∀ x, (f x).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs <;> simp_all [Nat.add_mul, Nat.add_comm]

@[simp] theorem length_pairs (n : Nat) : (pairs n).length = n*n := by
  unfold pairs
  rw [length_flat (k := n)] <;> simp

@[simp] theorem length_words (a : List α) (n : Nat) : (words a n).length = a.length ^ n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, length_flat (k := a.length ^ n)] <;> simp [ih, Nat.pow_succ, Nat.mul_comm]

@[simp] theorem length_subsets (xs : List α) : (subsets xs).length = 2 ^ xs.length := by
  induction xs <;> simp_all [subsets, Nat.pow_succ, Nat.mul_two]

theorem mem_words (a : List α) (n : Nat) (xs : List α) :
    xs ∈ words a n ↔ xs.length = n ∧ ∀ x ∈ xs, x ∈ a := by
  induction n generalizing xs with
  | zero => simp [words]; grind
  | succ n ih =>
    cases xs <;> simp [words, ih] <;> grind

theorem mem_subsets (xs ys : List α) : ys ∈ subsets xs ↔ ys.Sublist xs := by
  induction xs generalizing ys with
  | nil => simp [subsets]
  | cons a xs ih =>
    simp only [subsets, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (h | ⟨x,h,rfl⟩)
      · exact .cons _ h
      · exact .cons_cons _ h
    · intro h
      cases h with
      | cons _ h => exact .inl h
      | cons_cons _ h => exact .inr ⟨_, h, rfl⟩

theorem mem_pairs (n i j : Nat) : (i,j) ∈ pairs n ↔ i < n ∧ j < n := by
  simp [pairs]

end Hot100
