import Std

/-!
An exact input-query lower bound. A query reveals one complete input integer;
all local computation between queries is free. This is NOT a matching RAM
upper bound, and does not imply that linear running time is achievable.
-/
namespace ThreeSum.DecisionLowerBound

def HasTriple {n : Nat} (x : Fin n → Int) : Prop :=
  ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ x i + x j + x k = 0

def ones (n : Nat) : Fin n → Int := fun _ => 1

def changed {n : Nat} (p : Fin n) : Fin n → Int :=
  fun i => if i = p then -2 else 1

theorem ones_no (n : Nat) : ¬ HasTriple (ones n) := by
  intro ⟨i, j, k, _, _, _, hsum⟩
  simp [ones] at hsum

theorem changed_yes {n : Nat} (hn : 3 ≤ n) (p : Fin n) :
    HasTriple (changed p) := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hac : a ≠ c := by intro h; have := congrArg Fin.val h; dsimp [a, c] at this; omega
  have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; dsimp [b, c] at this; omega
  by_cases hpa : p = a
  · subst p
    exact ⟨a, b, c, hab, hbc, hac, by simp [changed, Ne.symm hab, Ne.symm hac]⟩
  · by_cases hpb : p = b
    · subst p
      exact ⟨b, a, c, Ne.symm hab, hac, hbc,
        by simp [changed, hab, Ne.symm hbc]⟩
    · exact ⟨p, a, b, hpa, hab, hpb,
        by simp [changed, Ne.symm hpa, Ne.symm hpb]⟩

/-- An adaptive deterministic decision tree using at most q input queries.
    Branching may depend on the complete integer returned by a query. -/
inductive Tree (n : Nat) : Nat → Type where
  | leaf {q : Nat} (answer : Bool) : Tree n q
  | query {q : Nat} (i : Fin n) (next : Int → Tree n q) : Tree n (q + 1)

def evaluate {n q : Nat} (tree : Tree n q) (x : Fin n → Int) : Bool :=
  match tree with
  | .leaf answer => answer
  | .query i next => evaluate (next (x i)) x

def trace {n q : Nat} (tree : Tree n q) (x : Fin n → Int) : List (Fin n) :=
  match tree with
  | .leaf _ => []
  | .query i next => i :: trace (next (x i)) x

theorem trace_length {n q : Nat} (tree : Tree n q) (x : Fin n → Int) :
    (trace tree x).length ≤ q := by
  induction tree with
  | leaf answer => simp [trace]
  | query i next ih => simpa [trace] using Nat.succ_le_succ (ih (x i))

/-- Inputs agreeing on the actual adaptive trace produce the same verdict. -/
theorem evaluate_agrees {n q : Nat} (tree : Tree n q) (x y : Fin n → Int)
    (h : ∀ i ∈ trace tree x, x i = y i) : evaluate tree x = evaluate tree y := by
  induction tree with
  | leaf answer => rfl
  | query i next ih =>
    have hi : x i = y i := h i (by simp [trace])
    simp only [evaluate, ← hi]
    apply ih (x i)
    intro j hj
    exact h j (by simp [trace, hj])

/-- Constant-sized integer inputs already suffice for the lower bound. -/
def BinaryInput {n : Nat} (x : Fin n → Int) : Prop :=
  ∀ i, x i = 1 ∨ x i = -2

theorem ones_binary (n : Nat) : BinaryInput (ones n) := by
  intro i
  exact Or.inl rfl

theorem changed_binary {n : Nat} (p : Fin n) : BinaryInput (changed p) := by
  intro i
  by_cases h : i = p <;> simp [changed, h]

def Correct {n q : Nat} (tree : Tree n q) : Prop :=
  ∀ x : Fin n → Int, BinaryInput x → (evaluate tree x = true ↔ HasTriple x)

/-- Every input position must occur on the all-ones execution trace. -/
theorem every_position_read {n q : Nat} (tree : Tree n q) (hn : 3 ≤ n)
    (correct : Correct tree) (p : Fin n) : p ∈ trace tree (ones n) := by
  apply Classical.byContradiction
  intro hp
  have hagree : ∀ i ∈ trace tree (ones n), ones n i = changed p i := by
    intro i hi
    have hip : i ≠ p := by intro he; subst i; exact hp hi
    simp [ones, changed, hip]
  have heval := evaluate_agrees tree (ones n) (changed p) hagree
  have hyes := (correct (changed p) (changed_binary p)).mpr (changed_yes hn p)
  have hno := (correct (ones n) (ones_binary n)).mp (heval.trans hyes)
  exact ones_no n hno

/-- At least n queries are necessary on the all-ones input itself. -/
theorem correct_trace_linear_lower {n q : Nat} (tree : Tree n q) (hn : 3 ≤ n)
    (correct : Correct tree) : n ≤ (trace tree (ones n)).length := by
  have hsub : List.finRange n ⊆ trace tree (ones n) := by
    intro p _
    exact every_position_read tree hn correct p
  have hlength := (List.nodup_finRange n).length_le_of_subset hsub
  simpa using hlength

theorem correct_query_budget_lower {n q : Nat} (tree : Tree n q) (hn : 3 ≤ n)
    (correct : Correct tree) : n ≤ q :=
  Nat.le_trans (correct_trace_linear_lower tree hn correct) (trace_length tree (ones n))

/-- Local brute force at a leaf. Its computation is free ONLY in the query
    model; it is not a claimed linear-time algorithm. -/
def slowDecision {n : Nat} (x : Fin n → Int) : Bool :=
  (List.finRange n).any fun i => (List.finRange n).any fun j =>
    (List.finRange n).any fun k =>
      i != j && j != k && i != k && x i + x j + x k == 0

theorem slowDecision_correct {n : Nat} (x : Fin n → Int) :
    slowDecision x = true ↔ HasTriple x := by
  simp [slowDecision, HasTriple, List.mem_finRange, Bool.and_eq_true]
  constructor
  · intro ⟨i, j, k, ⟨⟨hij, hjk⟩, hik⟩, hsum⟩
    exact ⟨i, j, hij, k, hjk, hik, hsum⟩
  · intro ⟨i, j, hij, k, hjk, hik, hsum⟩
    exact ⟨i, j, k, ⟨⟨hij, hjk⟩, hik⟩, hsum⟩

/-- Read each listed index and keep the observed values in the continuation. -/
def collect {n : Nat} (todo : List (Fin n)) (acc : Fin n → Int) : Tree n todo.length :=
  match todo with
  | [] => .leaf (slowDecision acc)
  | i :: rest => .query i fun value =>
      collect rest (fun j => if j = i then value else acc j)

theorem collect_correct {n : Nat} (todo : List (Fin n)) (acc x : Fin n → Int)
    (h : ∀ i, i ∉ todo → acc i = x i) :
    evaluate (collect todo acc) x = slowDecision x := by
  induction todo generalizing acc with
  | nil =>
    have heq : acc = x := funext fun i => h i (by simp)
    simp [collect, evaluate, heq]
  | cons i rest ih =>
    simp only [collect, evaluate]
    apply ih
    intro j hj
    by_cases hji : j = i
    · simp [hji]
    · simp only [hji, ↓reduceIte]
      exact h j (by simp [hji, hj])

/-- The matching n-query upper bound. All computation after the reads is
    charged zero by this query model, including the local brute-force search. -/
theorem exists_correct_tree_with_n_queries (n : Nat) :
    ∃ tree : Tree n n, Correct tree := by
  have htree : ∃ tree : Tree n (List.finRange n).length, Correct tree := by
    refine ⟨collect (List.finRange n) (fun _ => 0), ?_⟩
    intro x _
    have heval := collect_correct (List.finRange n) (fun _ => 0) x
      (fun i hi => False.elim (hi (List.mem_finRange i)))
    rw [heval]
    exact slowDecision_correct x
  exact Eq.mp (congrArg (fun q : Nat => ∃ tree : Tree n q, Correct tree)
    (List.length_finRange (n := n))) htree

theorem exact_query_optimum (n : Nat) (hn : 3 ≤ n) :
    (∃ tree : Tree n n, Correct tree) ∧
    (∀ q : Nat, ∀ tree : Tree n q, Correct tree → n ≤ q) :=
  ⟨exists_correct_tree_with_n_queries n,
    fun _ tree hc => correct_query_budget_lower tree hn hc⟩

end ThreeSum.DecisionLowerBound
