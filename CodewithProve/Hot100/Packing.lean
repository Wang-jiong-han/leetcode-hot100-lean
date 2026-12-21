import CodewithProve.Hot100.WordBreak
namespace Hot100.P416

-- A limb holds w+1 bits. The tariff for each shift and OR includes
-- every limb up to the total sum, even for short intermediate bitsets.
def bits (w limit : Nat) : List Nat → Nat × Nat
  | [] => (1,2)
  | x::xs =>
    let r := bits w limit xs
    (r.1 ||| (r.1 <<< x),r.2+8*(limit/(w+1)+1)+5)

theorem bit_spec (w t : Nat) (a : List Nat) (k : Nat) :
    (bits w t a).1.testBit k = true ↔ ∃ y : List Nat, y.Sublist a ∧ y.sum = k := by
  induction a generalizing k with
  | nil => cases k <;> simp [bits,Nat.testBit_add_one]
  | cons x xs ih =>
    simp only [bits,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,ih]
    constructor
    · rintro (⟨y,hy,e⟩|⟨hk,y,hy,e⟩)
      · exact ⟨y,hy.cons x,e⟩
      · exact ⟨x::y,hy.cons_cons x,by simp;omega⟩
    · rintro ⟨y,hy,e⟩
      rcases List.sublist_cons_iff.mp hy with h|⟨z,rfl,h⟩
      · exact .inl ⟨y,h,e⟩
      · simp at e
        exact .inr ⟨by omega,z,h,by omega⟩

theorem limbs (w : Nat) (a : List Nat) (k : Nat)
    (h : (bits w a.sum a).1.testBit k = true) : k/(w+1) ≤ a.sum/(w+1) := by
  obtain ⟨y,u,rfl⟩ := (bit_spec ..).mp h
  apply Nat.div_le_div_right
  clear h
  induction u <;> simp_all <;> omega

theorem time (w t : Nat) (a : List Nat) :
    (bits w t a).2 = a.length*(8*(t/(w+1)+1)+5)+2 := by
  induction a with
  | nil => simp [bits]
  | cons x xs ih => rw [bits,List.length_cons,Nat.succ_mul xs.length];simp only [ih];omega

def fast (w : Nat) (a : List Nat) :=
  let t := a.sum
  let b := bits w t a
  (t%2 == 0 && b.1.testBit (t/2),b.2 + 5*a.length+6)
theorem verified (w : Nat) (a : List Nat) :
    ((fast w a).1 = true ↔ ∃ y : List Nat, y.Sublist a ∧ 2*y.sum = a.sum) ∧
    (fast w a).2 = a.length*(8*(a.sum/(w+1)+1)+10)+8 := by
  simp only [fast,Bool.and_eq_true,beq_iff_eq,bit_spec,time]
  constructor
  · constructor
    · rintro ⟨h,x,s,e⟩; exact ⟨x,s,by omega⟩
    · rintro ⟨x,s,e⟩;exact ⟨by omega,x,s,by omega⟩
  · rw [Nat.mul_add a.length _ 5,Nat.mul_add a.length _ 10];omega
#guard (fast 63 [1,5,11,5]).1
end Hot100.P416
