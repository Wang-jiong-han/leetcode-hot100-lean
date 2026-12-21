import CodewithProve.Hot100.Carry
namespace Hot100.P11

def water (a : Nat → Nat) (i j : Nat) := (j-i) * min (a i) (a j)
def scanEnds (a : Nat → Nat) (i j best : Nat) : Nat × Nat :=
  if i < j then
    let b := max best (water a i j)
    let r := if a i < a j then scanEnds a (i+1) j b else scanEnds a i (j-1) b
    (r.1,r.2+15)
  else (best,2)
termination_by j-i
decreasing_by all_goals omega

def Window (a : Nat → Nat) (i j b v : Nat) :=
  b ≤ v ∧ (v = b ∨ ∃ x y, i ≤ x ∧ x < y ∧ y ≤ j ∧ v = water a x y) ∧
  ∀ x y, i ≤ x → x < y → y ≤ j → water a x y ≤ v

theorem shrink (a : Nat → Nat) (i j b : Nat) :
    Window a i j b (scanEnds a i j b).1 ∧ (scanEnds a i j b).2 = 15*(j-i)+2 := by
  rw [scanEnds]
  split
  · rename_i h
    let c := max b (water a i j)
    have hc : b ≤ c ∧ water a i j ≤ c ∧ (c = b ∨ c = water a i j) := by unfold c;omega
    simp only
    split
    · rename_i e
      obtain ⟨⟨l,p,u⟩,w⟩ := shrink a (i+1) j c
      refine ⟨⟨Nat.le_trans hc.1 l,?_,?_⟩,by change (scanEnds a (i+1) j c).2+15 = _; rw [w]; clear p; omega⟩
      · rcases p with p|⟨x,y,hx,hy,hj,hv⟩
        · rcases hc.2.2 with he|he
          · exact .inl (p.trans he)
          · exact .inr ⟨i,j,by omega,h,by omega,p.trans he⟩
        · exact .inr ⟨x,y,by omega,hy,hj,hv⟩
      · intro x y hx hy hj
        by_cases f : i = x
        · subst x
          apply Nat.le_trans _ (Nat.le_trans hc.2.1 l)
          exact Nat.mul_le_mul (by omega) (by omega)
        · exact u x y (by omega) hy hj
    · rename_i e
      obtain ⟨⟨l,p,u⟩,w⟩ := shrink a i (j-1) c
      refine ⟨⟨Nat.le_trans hc.1 l,?_,?_⟩,by change (scanEnds a i (j-1) c).2+15 = _; rw [w]; clear p; omega⟩
      · rcases p with p|⟨x,y,hx,hy,hj,hv⟩
        · rcases hc.2.2 with he|he
          · exact .inl (p.trans he)
          · exact .inr ⟨i,j,by omega,h,by omega,p.trans he⟩
        · exact .inr ⟨x,y,hx,hy,by omega,hv⟩
      · intro x y hx hy hj
        by_cases f : j = y
        · subst y
          apply Nat.le_trans _ (Nat.le_trans hc.2.1 l)
          exact Nat.mul_le_mul (by omega) (by omega)
        · exact u x y hx hy (by omega)
  · exact ⟨⟨by simp,Or.inl rfl,by intros;omega⟩,by simp only;omega⟩
termination_by j-i
decreasing_by all_goals omega

def fast (a : Nat → Nat) (n : Nat) := scanEnds a 0 (n-1) 0
theorem verified (a : Nat → Nat) (n : Nat) (h : 2 ≤ n) :
    (∃ i j, i < j ∧ j < n ∧ (fast a n).1 = water a i j) ∧
    (∀ i j, i < j → j < n → water a i j ≤ (fast a n).1) ∧
    (fast a n).2 = 15*(n-1)+2 := by
  unfold fast
  obtain ⟨⟨_,p,u⟩,w⟩ := shrink a 0 (n-1) 0
  refine ⟨?_,fun i j hi hj => u i j (by omega) hi (by omega),by simpa using w⟩
  rcases p with p|⟨x,y,_,hy,hj,hv⟩
  · have := u 0 1 (by decide) (by decide) (by omega)
    exact ⟨0,1,by omega,by omega,by omega⟩
  · exact ⟨x,y,hy,by omega,hv⟩

#guard (fast (fun i => #[1,8,6,2,5,4,8,3,7][i]?.getD 0) 9).1 == 49
end Hot100.P11
