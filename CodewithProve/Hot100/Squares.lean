import CodewithProve.Hot100.Amounts
namespace Hot100.P279
open Amount
-- Unit-cost integer square root for the initial bound only.
def coinsFor (n : Nat) := (List.range n.sqrt).map fun i => (i+1)*(i+1)
theorem member (n d : Nat) :
    d ∈ coinsFor n ↔ d ≤ n ∧ ∃ i, 0 < i ∧ d = i*i := by
  constructor
  · intro h
    obtain ⟨i,e,rfl⟩ := List.mem_map.mp h
    have hi := List.mem_range.mp e
    exact ⟨Nat.le_trans (Nat.mul_self_le_mul_self hi) (Nat.sqrt_le n),i+1,by omega,rfl⟩
  · rintro ⟨h,i,hi,rfl⟩
    have bound : i ≤ n.sqrt := by
      apply Decidable.byContradiction
      intro e
      have := Nat.mul_self_le_mul_self (by omega : n.sqrt.succ ≤ i)
      have := Nat.lt_succ_sqrt n
      omega
    exact List.mem_map.mpr ⟨i-1,List.mem_range.mpr (by omega),by rw [show i-1+1=i by omega]⟩

def Decomposition (n k : Nat) :=
  ∃ a : List Nat, (∀ x ∈ a, ∃ i, 0 < i ∧ x = i*i) ∧ a.sum = n ∧ a.length = k
theorem equiv (n k : Nat) : Pay (coinsFor n) n k ↔ Decomposition n k := by
  constructor
  · rintro ⟨a,h,s,l⟩
    exact ⟨a,fun x hx => ((member ..).mp (h x hx)).2,s,l⟩
  · rintro ⟨a,h,s,l⟩
    refine ⟨a,fun x hx => (member ..).mpr ⟨?_,h _ hx⟩,s,l⟩
    obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hx
    simp at s;omega

def fast (n : Nat) :=
  let a := coinsFor n
  let r := Amount.solve (fun _ => a) n
  (r.1.getD 0,r.2+8*n.sqrt+6)
theorem verified (n : Nat) :
    Decomposition n (fast n).1 ∧ (∀ k, Decomposition n k → (fast n).1 ≤ k) ∧
    (fast n).2 ≤ n*(12*n.sqrt+8)+8*n.sqrt+12 := by
  have pos : ∀ d ∈ coinsFor n, 0 < d := by
    intro d hd
    obtain ⟨_,i,h,rfl⟩ := (member ..).mp hd
    exact Nat.mul_pos h h
  obtain ⟨g,w⟩ := solved _ _ (coins _ pos) n n.sqrt (by simp [coinsFor])
  have one : Decomposition n n :=
    ⟨List.replicate n 1,by intro x hx; obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx;
                           exact ⟨1,by decide,rfl⟩,by simp,by simp⟩
  simp only [fast]
  refine ⟨?_,?_,by omega⟩ <;>
    cases e : (Amount.solve (fun _ => coinsFor n) n).1 <;> rw [e] at g
  · exact False.elim (g n ((equiv ..).mpr one))
  · exact (equiv ..).mp g.1
  · exact False.elim (g n ((equiv ..).mpr one))
  · exact fun k h => g.2 k ((equiv ..).mpr h)
#guard (fast 12).1 == 3
#guard (fast 13).1 == 2
end Hot100.P279
