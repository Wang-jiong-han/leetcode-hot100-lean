import CodewithProve.Hot100.Refine

namespace Hot100
open ThreeSum.DecisionLowerBound Probe

-- A useful variant when *every* legal input has exactly one solution.
-- The zero oracle is only the path used by the adversary.
theorem P1.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ p : Fin n, evaluate t (spike p) = decide (p.val < n/2)) :
    n/2 ≤ q := by
  let seen := trace t (base n)
  let offset := if evaluate t (base n) then n/2 else 0
  have bound (i : Fin (n/2)) : offset + i.val < n := by
    unfold offset
    split <;> omega
  let pack : Fin (n/2) → Fin n := fun i => ⟨offset+i.val,bound i⟩
  have hd : ((List.finRange (n/2)).map pack).Nodup := by
    simp only [List.Nodup,List.pairwise_map]
    apply (List.nodup_finRange (n/2)).imp
    intro i j ne eq
    apply ne
    have ev := congrArg Fin.val eq
    apply Fin.ext
    simp [pack] at ev
    exact ev
  have sub : (List.finRange (n/2)).map pack ⊆ seen := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    apply Classical.byContradiction
    intro h
    have he := evaluate_agrees t (base n) (spike (pack i)) (by
      intro j hj
      have ne : j ≠ pack i := by intro e; exact h (e ▸ hj)
      simp [base,spike,ne])
    rw [ok] at he
    cases e : evaluate t (base n) <;> simp [pack,offset,e] at he <;> omega
  simpa using Nat.le_trans (hd.length_le_of_subset sub) (trace_length t (base n))

theorem probe_positive {n q : Nat} (t : Machine n q) (prop : (Fin n → Int) → Prop)
    (ok : ∀ x, evaluate t x = true ↔ prop x)
    (h0 : ¬ prop (base n)) (h1 : ∀ p, prop (spike p)) : n ≤ q := by
  apply sensitive t
  · cases h : evaluate t (base n) with
    | false => rfl
    | true => exact False.elim (h0 ((ok _).mp h))
  · exact fun p => (ok _).mpr (h1 p)

-- Prefix a zero. The value threshold tests a strictly profitable trade.
def profit (x : Fin n → Int) :=
  ∃ i j : Nat, i < j ∧ j ≤ n ∧ (0::List.ofFn x).getD i 0 < (0::List.ofFn x).getD j 0

theorem P121.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, evaluate t x = true ↔ profit x) : n ≤ q := by
  apply probe_positive t profit ok
  · have zero : ∀ i : Nat, (0::List.ofFn (base n)).getD i 0 = 0 := by
      intro i
      cases i with
      | zero => rfl
      | succ i =>
        by_cases hi : i < n <;> simp [base,hi]
    rintro ⟨i,j,_,_,h⟩
    rw [zero,zero] at h
    omega
  · intro p
    refine ⟨0,p.val+1,by omega,by omega,?_⟩
    simp [spike]

-- One fixed zero next to the n variable positions.
theorem P128.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, evaluate t x = true ↔ ∃ v : Int,
      v ∈ (0::List.ofFn x) ∧ v+1 ∈ (0::List.ofFn x)) : n ≤ q := by
  apply probe_positive t _ ok
  · simp [List.mem_ofFn,base]
  · intro p
    exact ⟨0, by simp, List.mem_cons.mpr (.inr (List.mem_ofFn.mpr ⟨p,by simp [spike]⟩))⟩

-- The target is one. On the hard inputs zero/nonzero count suffices.
def SegmentOne (x : Fin n → Int) := ∃ l b r : List Int, List.ofFn x = l ++ b ++ r ∧ b.sum = 1

theorem P560.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, evaluate t x = true ↔ SegmentOne x) : n ≤ q := by
  apply probe_positive t _ ok
  · rintro ⟨l,b,r,e,h⟩
    have hz : ∀ y ∈ b, y = (0 : Int) := by
      intro y hy
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (show y ∈ List.ofFn (base n) by simp [e,hy])
      rfl
    clear e
    have hs : b.sum = 0 := by
      clear h
      induction b with
      | nil => rfl
      | cons x xs ih =>
        rw [List.sum_cons,hz x (by simp),ih (fun v hv => hz v (by simp [hv]))]
        rfl
    omega
  · intro p
    obtain ⟨l,r,e⟩ := List.append_of_mem (List.mem_ofFn.mpr ⟨p,by simp [spike]⟩ :
      (1 : Int) ∈ List.ofFn (spike p))
    exact ⟨l,[1],r,by simpa using e,by simp⟩

-- Boolean alphabet on these slices is represented by 0 and 1.
def BitInput (x : Fin n → Int) := ∀ i, x i = 0 ∨ x i = 1
theorem bit_probe {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔ ∃ i, x i = 1)) : n ≤ q := by
  apply sensitive t
  · cases h : evaluate t (base n) with
    | false => rfl
    | true =>
      have := (ok _ (fun i => .inl rfl)).mp h
      simp at this
  · intro p
    exact (ok _ (by intro i; by_cases e : i = p <;> simp [spike,e])).mpr ⟨p,by simp [spike]⟩

-- On a flat histogram, positive area iff some bar is positive.
theorem P84.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔
      ∃ i j : Fin n, i ≤ j ∧ ∀ k, i ≤ k → k ≤ j → x k = 1)) : n ≤ q := by
  apply bit_probe t
  intro x hx
  rw [ok x hx]
  constructor
  · rintro ⟨i,j,h,f⟩; exact ⟨i,f i (by omega) h⟩
  · rintro ⟨i,h⟩
    exact ⟨i,i,by omega,fun k u v => by rw [show k = i by omega]; exact h⟩

-- Fix a last wall of height one. Other n bars are binary.
theorem P11.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔
      ∃ i : Fin n, 0 < (Int.ofNat (n-i.val)) * min (x i) 1)) : n ≤ q := by
  apply bit_probe t
  intro x hx
  rw [ok x hx]
  constructor
  · rintro ⟨i,hi⟩
    rcases hx i with h|h
    · simp [h,show min (0 : Int) 1 = 0 by decide] at hi
    · exact ⟨i,h⟩
  · rintro ⟨i,h⟩
    exact ⟨i,by simp [h]; omega⟩

-- Every node in a 1-by-n grid is a component member exactly when it
-- is land. A positive island count is equivalent to nonempty land.
theorem P200.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔
      (List.ofFn x).filter (· == 1) ≠ [])) : n ≤ q := by
  apply bit_probe t
  intro x hx
  rw [ok x hx]
  simp [List.filter_eq_nil_iff,List.mem_ofFn]

-- A one-row binary grid has no rotten oranges. It is impossible to
-- finish iff at least one fresh orange is present.
theorem P994.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔
      (1 : Int) ∈ List.ofFn x)) : n ≤ q := by
  apply bit_probe t
  intro x hx
  rw [ok x hx,List.mem_ofFn]

end Hot100
