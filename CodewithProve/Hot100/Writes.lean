import CodewithProve.Hot100.Generation
namespace Hot100

-- Singleton intervals spaced on the integer grid. Covering 2*i also
-- forces the output interval to start at i, otherwise it fills a gap.
theorem P56.lower (n w : Nat) (out : List P56.Interval)
    (ok : ∀ z, P56.covers out z ↔ ∃ i : Nat, i < n ∧ z = 2*(i:Int))
    (writes : out.length ≤ w) : n ≤ w := by
  have sub : List.range n ⊆ out.map (fun i => i.1.toNat) := by
    intro i hi
    obtain ⟨⟨a,b⟩,h,lo,up⟩ := (ok _).mpr ⟨i,List.mem_range.mp hi,rfl⟩
    simp only at lo up
    have eq : a = i := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨j,_,hj⟩ := (ok (2*i-1)).mp ⟨(a,b),h,by simp only; omega,by simp only; omega⟩
      omega
    exact List.mem_map.mpr ⟨(a,b),h,by simp [eq]⟩
  have := List.nodup_range.length_le_of_subset sub
  simp at this; omega

-- A sum with n+1 decimal digits, e.g. n nines plus one.
theorem P2.lower (n w : Nat) (out : List Nat)
    (valid : ∀ x ∈ out, x < 10) (ok : P2.number out = 10^n)
    (writes : out.length ≤ w) : n+1 ≤ w := by
  have h := P2.numberBound out valid
  rw [ok] at h
  apply Classical.byContradiction
  intro ne
  have := Nat.pow_le_pow_right (by decide : 10 > 0) (show out.length ≤ n by omega)
  omega

-- The valid combination of T copies of 1 must be fully emitted.
theorem P39.lower (t w : Nat) (out : List (List Nat))
    (complete : ∀ xs : List Nat, (∀ x ∈ xs, x = 1) → xs.sum = t → xs ∈ out)
    (writes : out.flatten.length ≤ w) : t ≤ w := by
  have one (n : Nat) : (List.replicate n 1).sum = n := by
    induction n <;> simp_all [List.replicate_succ,Nat.add_comm]
  obtain ⟨a,b,h⟩ := List.append_of_mem (complete (List.replicate t 1) (by simp) (one _))
  rw [h,List.flatten_append,List.length_append,List.flatten_cons,List.length_append,
    List.length_replicate] at writes
  omega

-- Each output is a board of n by n characters, with no sharing.
theorem P51.lower (n w : Nat) (out : List (List (List Char)))
    (boards : ∀ b ∈ out, b.length = n ∧ ∀ r ∈ b, r.length = n)
    (writes : out.flatten.flatten.length ≤ w) :
    out.length*n*n ≤ w := by
  have h : ∀ r ∈ out.flatten, r.length = n := by
    intro r hr
    obtain ⟨b,hb,hr⟩ := List.mem_flatten.mp hr
    exact (boards b hb).2 r hr
  rw [cell_count _ n h,cell_count _ n (fun b hb => (boards b hb).1)] at writes
  exact writes

-- Distinct decreasing array [2k-1,...,0] wraps to [0,...,2k-1].
-- Even length excludes a fixed midpoint. One write changes one cell.
theorem P31.lower (k w : Nat) (touched : List Nat)
    (changes : ∀ i < 2*k, 2*k-1-i ≠ i → i ∈ touched)
    (writes : touched.length ≤ w) : 2*k ≤ w := by
  have sub : List.range (2*k) ⊆ touched := by
    intro i hi
    have := List.mem_range.mp hi
    exact changes i this (by omega)
  simpa using Nat.le_trans (List.nodup_range.length_le_of_subset sub) writes

-- Query streams. Count emitted answers; discarded update acknowledgements
-- are free. The witness streams consist of a single insert followed by q
-- identical queries on a nonempty structure.
namespace P146
theorem stream (q : Nat) (r : List (Option Nat)) :
    (drive (P146.step 1) ([(0,7)],r) (List.replicate q (.get 0))).1.2.length = r.length + q := by
  induction q generalizing r with
  | zero => rfl
  | succ q ih =>
    rw [List.replicate_succ,drive]
    change (drive (P146.step 1) ([(0,7)],(some 7)::r) (List.replicate q (.get 0))).1.2.length = _
    rw [ih,List.length_cons]; omega
end P146
theorem P146.lower (q w : Nat) (out : List (Option Nat))
    (ok : out = (P146.run 1 ((.put 0 7)::List.replicate q (.get 0))).1.2)
    (writes : out.length ≤ w) : q ≤ w := by
  rw [ok] at writes
  have h := P146.stream q []
  simp only [List.length_nil,Nat.zero_add] at h
  exact Nat.le_trans (Nat.le_of_eq h.symm) writes

namespace P155
theorem stream (q : Nat) (r : List (Option Int)) :
    (drive (P155.step) ([7],r) (List.replicate q .getMin)).1.2.length = r.length + q := by
  induction q generalizing r with
  | zero => rfl
  | succ q ih =>
    rw [List.replicate_succ,drive]
    change (drive (P155.step) ([7],(some 7)::r) (List.replicate q .getMin)).1.2.length = _
    rw [ih,List.length_cons]; omega
end P155
theorem P155.lower (q w : Nat) (out : List (Option Int))
    (ok : out = (P155.run ((.push 7)::List.replicate q .getMin)).1.2)
    (writes : out.length ≤ w) : q ≤ w := by
  rw [ok] at writes
  have h := P155.stream q []
  simp only [List.length_nil,Nat.zero_add] at h
  exact Nat.le_trans (Nat.le_of_eq h.symm) writes

namespace P295
theorem stream (q : Nat) (r : List (Int)) :
    (drive (P295.step) ([7],r) (List.replicate q .median)).1.2.length = r.length + q := by
  induction q generalizing r with
  | zero => rfl
  | succ q ih =>
    rw [List.replicate_succ,drive]
    change (drive (P295.step) ([7],(P4.run [7] []).1.sum::r) (List.replicate q .median)).1.2.length = _
    rw [ih,List.length_cons]; omega
end P295
theorem P295.lower (q w : Nat) (out : List (Int))
    (ok : out = (P295.run ((.add 7)::List.replicate q .median)).1.2)
    (writes : out.length ≤ w) : q ≤ w := by
  rw [ok] at writes
  have h := P295.stream q []
  simp only [List.length_nil,Nat.zero_add] at h
  exact Nat.le_trans (Nat.le_of_eq h.symm) writes


-- A nested grammar with depth n, source length 3*n+1 and output 2^n.
def twice : Nat → List Char
  | 0 => ['a']
  | n+1 => let s := twice n; s ++ s
theorem P394.lower (n w : Nat) (out : List Char)
    (ok : out = twice n) (writes : out.length ≤ w) : 2^n ≤ w := by
  have h : (twice n).length = 2^n := by
    clear ok writes
    induction n <;> simp_all [twice,Nat.pow_succ,Nat.mul_two]
  rwa [ok,h] at writes

-- Bit-output bounds for scalar results. b bits encode only [0,2^b).
theorem P70.lower (n b : Nat) (fits : (ways (2*n)).length < 2^b) : n < b := by
  have grow (k : Nat) : (ways k).length ≤ (ways (k+1)).length := by
    cases k with
    | zero => decide
    | succ k =>
      rw [ways.eq_3]
      simp
  have h (k : Nat) : 2^k ≤ (ways (2*k)).length := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.mul_succ,ways.eq_3,List.length_append,List.length_map,List.length_map,Nat.pow_succ]
      have := grow (2*k); omega
  apply Classical.byContradiction
  intro hn
  have := Nat.pow_le_pow_right (by decide : 2 > 0) (show b ≤ n by omega)
  exact Nat.not_lt_of_le (Nat.le_trans this (h n)) fits
end Hot100
