import CodewithProve.Hot100.Edit
namespace Hot100.Floyd

structure Chain where
  first : Nat
  next : Nat → Nat
def path (c : Chain) : Nat → Nat
  | 0 => c.first
  | i+1 => c.next (path c i)

def DistinctTo (c : Chain) (n : Nat) :=
  ∀ i j, i < j → j < n → path c i ≠ path c j

structure Loop (c : Chain) (m p : Nat) : Prop where
  positive : 0 < p
  closes : path c m = path c (m+p)
  simple : DistinctTo c (m+p)

theorem firstLoop (c : Chain) (n : Nat) (h : ¬DistinctTo c (n+1)) :
    ∃ m p, m+p ≤ n ∧ Loop c m p := by
  induction n with
  | zero => exact False.elim (h (by intro i j hi hj;omega))
  | succ n ih =>
    by_cases d : DistinctTo c (n+1)
    · apply Classical.byContradiction
      intro hn
      apply h
      intro i j hi hj he
      by_cases e : j < n+1
      · exact d i j hi e he
      have eq : i+(j-i) = j := by omega
      apply hn
      refine ⟨i,j-i,by omega,by omega,by rw [eq];exact he,?_⟩
      rw [eq,show j = n+1 by omega];exact d
    · obtain ⟨m,p,w,hp⟩ := ih d
      exact ⟨m,p,by omega,hp⟩

theorem finite (c : Chain) (n : Nat) (h : ∀ j, path c j < n) :
    ∃ m p, m+p ≤ n ∧ Loop c m p := by
  apply firstLoop
  intro d
  have nd : ((List.range (n+1)).map (path c)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact List.pairwise_lt_range.imp_of_mem fun _ hy lt => d _ _ lt (List.mem_range.mp hy)
  have sub : (List.range (n+1)).map (path c) ⊆ List.range n := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (h i)
  have := nd.length_le_of_subset sub
  simp at this; omega

theorem travel {c : Chain} {i j : Nat} (h : path c i = path c j) (k : Nat) :
    path c (i+k) = path c (j+k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact congrArg c.next ih

variable {c : Chain} {m p : Nat}
theorem Loop.period (h : Loop c m p) (i : Nat) (hi : m ≤ i) : path c i = path c (i+p) := by
  have := travel h.closes (i-m)
  rwa [show m+(i-m) = i by omega,show m+p+(i-m) = i+p by omega] at this

theorem Loop.multi (h : Loop c m p) (i k : Nat) (hi : m ≤ i) :
    path c i = path c (i+p*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact ih.trans (h.period _ (by omega))

theorem Loop.before (h : Loop c m p) (i j : Nat) (hi : i < m) (hj : i < j) :
    path c i ≠ path c j := by
  have hp := h.positive
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases e : j < m+p
    · exact h.simple i j hj e
    · have z := h.period (j-p) (by omega)
      rw [show j-p+p = j by omega] at z
      rw [← z]
      exact ih (j-p) (by omega) (by omega)

theorem Loop.meet (h : Loop c m p) :
    ∃ k, 0 < k ∧ k ≤ m+p ∧ path c k = path c (k+k) := by
  let k := p*(m/p+1)
  have hm := Nat.mod_add_div m p
  have hp := Nat.mod_lt m h.positive
  have hk : m < k ∧ k ≤ m+p := by unfold k;rw [Nat.mul_succ];omega
  exact ⟨k,by omega,hk.2,h.multi k (m/p+1) (by omega)⟩

theorem Loop.reset (h : Loop c m p) (k : Nat) (hk : 0 < k)
    (e : path c k = path c (k+k)) : path c m = path c (k+m) := by
  have big : k ≤ p*k := by
    rw [Nat.mul_comm]
    exact Nat.le_mul_of_pos_right k h.positive
  have z := travel e (m+p*k-k)
  rw [show k+(m+p*k-k) = m+p*k by omega,
      show k+k+(m+p*k-k) = k+m+p*k by omega] at z
  exact (h.multi m k (by omega)).trans (z.trans (h.multi (k+m) k (by omega)).symm)
end Hot100.Floyd
