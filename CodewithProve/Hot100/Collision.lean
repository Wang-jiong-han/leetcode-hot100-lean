import CodewithProve.Hot100.Comparison

namespace Hot100.Duplicate
open ThreeSum.DecisionLowerBound

abbrev Index (n : Nat) := Fin (n+1)
abbrev Input (n : Nat) := Index n → Int

def repeats (x : Input n) (d : Int) :=
  ∃ i j, i ≠ j ∧ x i = d ∧ x j = d

def valid (x : Input n) (d : Int) :=
  (∀ i, 1 ≤ x i ∧ x i ≤ n) ∧ repeats x d ∧ ∀ y, repeats x y → y = d

-- The partial transcript extends to a permutation of 0..n. Zero is
-- a hole, *never* exposed by the adversary. Final completions replace
-- the hole with either 1 or 2. Both are legal instances.
structure Partial (x : Input n) (p : Index n) : Prop where
  bounds : ∀ i, 0 ≤ x i ∧ x i ≤ n
  injective : ∀ i j, x i = x j → i = j
  hole : x p = 0
  onto : ∀ a : Int, 0 ≤ a → a ≤ n → ∃ i, x i = a

def exchange (p j i : Index n) := if i = p then j else if i = j then p else i

theorem twice (p j i : Index n) : exchange p j (exchange p j i) = i := by
  unfold exchange; grind

theorem move {x : Input n} {p : Index n} (h : Partial x p) (j : Index n) :
    Partial (x ∘ exchange p j) j := by
  refine ⟨fun _ => h.bounds _,?_,?_,?_⟩
  · intro i k he
    have hh := congrArg (exchange p j) (h.injective _ _ he)
    simpa only [twice] using hh
  · by_cases he : j = p <;> simp [exchange,he,h.hole]
  · intro a lo hi
    obtain ⟨i,hi⟩ := h.onto a lo hi
    exact ⟨exchange p j i,by simp [twice,hi]⟩

def fill (x : Input n) (p : Index n) (a : Int) : Input n :=
  fun i => if i = p then a else x i

theorem legal {x : Input n} {p} (h : Partial x p) (a : Int) (lo : 1 ≤ a) (hi : a ≤ n) :
    valid (fill x p a) a := by
  refine ⟨?_,?_,?_⟩
  · intro i
    have ⟨l,r⟩ := h.bounds i
    have hz : x i = 0 → i = p := fun e => h.injective _ _ (e.trans h.hole.symm)
    unfold fill; split <;> grind
  · obtain ⟨i,hi⟩ := h.onto a (by omega) hi
    have ne : i ≠ p := by intro e; rw [e,h.hole] at hi; omega
    exact ⟨i,p,ne,by simp [fill,ne,hi],by simp [fill]⟩
  · rintro y ⟨i,j,ne,e,f⟩
    by_cases ip : i = p
    · simpa [fill,ip,eq_comm] using e
    by_cases jp : j = p
    · simpa [fill,jp,eq_comm] using f
    simp [fill,ip,jp] at e f
    exact False.elim (ne (h.injective _ _ (e.trans f.symm)))

def agrees (seen : List (Index n)) (x y : Input n) := ∀ i ∈ seen, x i = y i

theorem fresh (l : List (Index n)) (h : l.length < n+1) : ∃ i, i ∉ l := by
  apply Classical.byContradiction
  intro he
  have sub : List.finRange (n+1) ⊆ l := by
    intro i _
    exact Classical.byContradiction fun e => he ⟨i,e⟩
  have := (List.nodup_finRange _).length_le_of_subset sub
  rw [List.length_finRange] at this
  omega

theorem force {n q} (hn : 2 ≤ n) (t : Probe.Machine (n+1) q)
    (seen : List (Index n)) (x : Input n) (p : Index n) (hp : p ∉ seen)
    (h : Partial x p)
    (ok : ∀ (y : Input n) d, Duplicate.valid y d → agrees seen x y → (evaluate t y = true ↔ d = 1)) :
    n < seen.length + q := by
  induction t generalizing seen x p with
  | leaf b =>
    have he (a : Int) : agrees seen x (fill x p a) := by
      intro i hi
      have ne : i ≠ p := fun e => hp (e ▸ hi)
      simp [fill,ne]
    have yes := (ok _ 1 (legal h _ (by decide) (by omega)) (he _)).mpr rfl
    have no := (ok _ 2 (legal h _ (by decide) (by omega)) (he _)).mp
    exact False.elim ((by decide : (2:Int) ≠ 1) (no yes))
  | @query k i next ih =>
    apply Classical.byContradiction
    intro short
    obtain ⟨j,hj⟩ := fresh (i::seen) (by simp; omega)
    let r := if i = p then j else p
    have hr : r ∉ i::seen := by unfold r; grind
    let z := x ∘ exchange p r
    have hold : agrees seen x z := by
      intro a ha
      have e : a ≠ p := fun e => hp (e ▸ ha)
      have f : a ≠ r := fun e => hr (List.mem_cons_of_mem i (e ▸ ha))
      simp [z,exchange,e,f]
    have lb := ih (z i) (i::seen) z r hr (move h r) (by
      intro y d hy he
      have ey := he i (by simp)
      have g : agrees seen x y := fun a ha =>
        (hold _ ha).trans (he _ (List.mem_cons_of_mem _ ha))
      have ht := ok _ _ hy g
      rw [evaluate,← ey] at ht
      exact ht)
    simp only [List.length_cons] at lb
    omega
end Hot100.Duplicate

namespace Hot100
open Duplicate ThreeSum.DecisionLowerBound

-- Even the decision "is the duplicate 1?" requires n+1 probes.
theorem P287.lower {n q} (hn : 2 ≤ n) (t : Probe.Machine (n+1) q)
    (ok : ∀ (y : Input n) d, Duplicate.valid y d → (evaluate t y = true ↔ d = 1)) : n+1 ≤ q := by
  let x : Input n := fun i => i.val
  let p : Index n := ⟨0,by omega⟩
  have h : Partial x p := by
    refine ⟨?_,?_,rfl,?_⟩
    · intro i; unfold x; omega
    · intro i j he; apply Fin.ext; exact Int.ofNat_inj.mp he
    · intro a lo hi
      exact ⟨⟨a.toNat,by omega⟩,by simp [x]; omega⟩
  have := force hn t [] x p (by simp) h (fun y d hy _ => ok y d hy)
  rw [List.length_nil,Nat.zero_add] at this; omega
end Hot100
