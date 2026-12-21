import CodewithProve.Hot100.StringBounds
import CodewithProve.Hot100.Products
namespace Hot100
open ThreeSum.DecisionLowerBound Probe

-- A list with a single distinguished entry, all other cells are zero.
theorem split_spike (p : Fin n) : ∃ a b : Nat, a+b+1 = n ∧
    cells (spike p) = zeros a ++ 1 :: zeros b := by
  refine ⟨p.val,n-p.val-1,by omega,?_⟩
  apply List.ext_getElem
  · simp [cells,zeros]; omega
  intro i hi hj
  simp only [cells,List.getElem_ofFn,spike]
  by_cases h : i < p.val
  · rw [List.getElem_append_left (by simp [zeros,h])]
    simp [zeros,Fin.ext_iff]; omega
  · rw [List.getElem_append_right (by simp [zeros]; omega)]
    by_cases he : i = p.val
    · simp [zeros,he]
    · simp only [zeros,List.length_replicate,Fin.ext_iff,he,↓reduceIte]
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show i-p.val ≠ 0 by omega)
      simp only [hk,List.getElem_cons_succ,List.getElem_replicate]

theorem zeros_sum (n : Nat) : (zeros n).sum = 0 := by
  induction n <;> simp_all [zeros,List.replicate_succ]

theorem spike_sum (p : Fin n) : (cells (spike p)).sum = 1 := by
  obtain ⟨a,b,_,e⟩ := split_spike p
  simp [e,zeros_sum]

-- Walls of height one at both ends. Each interior column contributes
-- exactly 1 - height to the volume. We observe whether the tank loses water.
theorem P42.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔
      (n:Int) - (cells x).sum < n)) : n ≤ q := by
  apply on_family t _ ok
  · simp [base_eq,zeros_sum]
  · intro p; rw [spike_sum]; omega

-- Monotone n×n grid. Only the anti-diagonal depends on the input.
def diagGrid (x : Fin n → Int) (i j : Fin n) : Int :=
  if i.val+j.val+1 < n then -1 else if i.val+j.val+1 = n then x i else 2

theorem monotoneGrid (x : Fin n → Int) (hx : BitInput x) (i j k l : Fin n)
    (hi : i ≤ k) (hj : j ≤ l) : diagGrid x i j ≤ diagGrid x k l := by
  have := hx i
  have := hx k
  by_cases e : i = k
  · subst i; unfold diagGrid; split <;> grind
  · unfold diagGrid; split <;> grind

theorem P240.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔ ∃ i j, diagGrid x i j = 1)) :
    n ≤ q := by
  apply on_family t _ ok
  · rintro ⟨i,j,h⟩
    unfold diagGrid base at h
    split at h <;> grind
  · intro p
    refine ⟨p,⟨n-1-p.val,by omega⟩,?_⟩
    simp [diagGrid,spike]; omega

-- Append one final unit step after the input. This allows a skip from
-- every variable position, even the last one.
theorem P45.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔
      ∃ i : Fin n, (i.val:Int)+2 ≤ (n:Int)+1 ∧ 1+x i ≥ 2)) : n ≤ q := by
  apply on_family t _ ok
  · simp [base]
  · intro p; exact ⟨p,by omega,by simp [spike]⟩

-- Jump sizes 1-x[i]. A blocked cut means no edge crosses from its left.
def Blocked (x : Fin n → Int) :=
  ∃ cut : Fin n, ∀ i ≤ cut, (i.val:Int) + (1-x i) ≤ cut.val

theorem P55.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔ Blocked x)) : n ≤ q := by
  apply on_family t _ ok
  · rintro ⟨c,h⟩
    have := h c (by omega)
    simp [base] at this; omega
  · intro p
    refine ⟨p,?_⟩
    intro i hi
    unfold spike
    split <;> omega

theorem P198.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔
      ∃ v, P198.Legal (cells x) v ∧ v > 0)) : n ≤ q := by
  apply on_family t _ ok
  · rintro ⟨v,⟨b,h⟩,hv⟩
    have zero (a : List Int) (b v) (pl : P198.Plan a b v)
        (hz : ∀ i ∈ a, i = 0) : v = 0 := by
      induction pl with
      | empty => rfl
      | pass _ _ ih => exact ih (fun i hi => hz i (by simp [hi]))
      | take x _ ih => rw [ih (fun i hi => hz i (by simp [hi])),hz x (by simp)]; rfl
    have := zero _ _ _ h (by simp [base_eq,zeros])
    omega
  · intro p
    obtain ⟨a,b,_,e⟩ := split_spike p
    have skip (l r : List Int) (b v) (h : P198.Plan l b v) : P198.Legal (l++r) v := by
      induction r using snocInd with
      | nil => simp; exact ⟨_,h⟩
      | push r x ih =>
        rw [← List.append_assoc]
        exact ⟨false,.pass _ ih.choose_spec⟩
    have pass (l : List Int) : P198.Plan l false 0 := by
      induction l using snocInd with
      | nil => exact .empty
      | push l x ih => exact .pass _ ih
    rw [e,← List.singleton_append,← List.append_assoc]
    exact ⟨1,skip _ _ _ _ (.take 1 (pass (zeros a))),by decide⟩

-- Insert a fixed zero before the bits. LIS exceeds one iff an
-- increasing pair exists.
theorem P300.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔
      ∃ a b : Int, a < b ∧ [a,b].Sublist (0::cells x))) : n ≤ q := by
  apply on_family t _ ok
  · rintro ⟨a,b,lt,h⟩
    have hz : ∀ v ∈ 0::cells (base n), v = (0:Int) := by simp [base_eq,zeros]
    have := hz a (h.subset (by simp))
    have := hz b (h.subset (by simp))
    omega
  · intro p
    exact ⟨0,1,by decide,.cons_cons 0 (List.singleton_sublist.mpr (one_mem p))⟩

theorem P152.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔
      ∃ v, P152.inside (cells x) v ∧ 0 < v)) : n ≤ q := by
  apply on_family t _ ok
  · rintro ⟨v,⟨l,b,r,e,hb,rfl⟩,h⟩
    cases b with
    | nil => contradiction
    | cons x xs =>
      have hm : x ∈ cells (base n) := by rw [e]; simp
      simp [List.mem_ofFn,cells,base] at hm
      obtain ⟨_,rfl⟩ := hm
      simp at h
  · intro p
    obtain ⟨l,r,e⟩ := List.append_of_mem (one_mem p)
    exact ⟨1,⟨l,[1],r,by simpa using e,by simp,by simp⟩,by decide⟩

-- Map each bit x to the positive number 2+x, and concatenate n
-- more twos. On the base input either half has equal sum. One flipped
-- bit makes the total odd.
def doubled (x : Fin n → Int) := ((cells x).map (2+·)) ++ List.replicate n 2

theorem P416.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔ ¬ ∃ b : List Int,
      b.Sublist (doubled x) ∧ 2*b.sum = (doubled x).sum)) : n ≤ q := by
  have sums (l : List Int) : (l.map (2+·)).sum = 2*(l.length:Int)+l.sum := by
    induction l <;> simp_all <;> omega
  have rep (m : Nat) : (List.replicate m (2:Int)).sum = 2*(m:Int) := by
    induction m <;> simp_all [List.replicate_succ] <;> omega
  apply on_family t _ ok
  · intro h
    refine h ⟨List.replicate n 2, List.sublist_append_right ..,?_⟩
    rw [doubled,List.sum_append,sums,base_eq,zeros_sum,rep]
    simp [zeros]; omega
  · rintro p ⟨b,_,e⟩
    rw [doubled,List.sum_append,sums,spike_sum,rep] at e
    omega

-- One-row min path sum is the sum along its only path.
theorem P64.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔ 0 < (cells x).sum)) : n ≤ q := by
  apply on_family t _ ok
  · simp [base_eq,zeros_sum]
  · intro p; rw [spike_sum]; decide
end Hot100
