import CodewithProve.Hot100.Container
namespace Hot100.Jumps
-- Paths use strictly forward edges, so an endpoint ≤ goal never
-- requires a value outside the input. k is a budget, not an exact count.
def Within (a : Nat → Nat) : Nat → Nat → Prop
  | 0,j => j = 0
  | k+1,j => Within a k j ∨ ∃ i, Within a k i ∧ i < j ∧ j ≤ i + a i

def extend (a : Nat → Nat) (lo best : Nat) : Nat → Nat × Nat
  | 0 => (best,2)
  | n+1 =>
    let z := extend a (lo+1) (max best (lo+a lo)) n
    (z.1,z.2+8)

theorem expansion (a : Nat → Nat) (lo best n : Nat) :
    let z := extend a lo best n
    z.2 = 8*n+2 ∧ ∀ j, j ≤ z.1 ↔ j ≤ best ∨ ∃ i, lo ≤ i ∧ i < lo+n ∧ j ≤ i+a i := by
  induction n generalizing lo best with
  | zero => simp [extend]; omega
  | succ n ih =>
    obtain ⟨e,h⟩ := ih (lo+1) (max best (lo+a lo))
    simp only [extend,e,h]
    refine ⟨by omega,fun j => ⟨?_,?_⟩⟩
    · rintro (he|⟨i,h1,h2,h3⟩)
      · by_cases hj : j ≤ best
        · exact .inl hj
        · exact .inr ⟨lo,by omega,by omega,by omega⟩
      · exact .inr ⟨i,by omega,by omega,h3⟩
    · rintro (he|⟨i,h1,h2,h3⟩)
      · exact .inl (by omega)
      · by_cases hi : lo = i
        · subst i; exact .inl (by omega)
        · exact .inr ⟨i,by omega,by omega,h3⟩

def layers (a : Nat → Nat) (g lo hi k : Nat) : Option Nat × Nat :=
  if g ≤ hi then (some k,3) else
    let z := extend a lo hi (hi+1-lo)
    if hi < z.1 then
      let r := layers a g (hi+1) z.1 (k+1)
      (r.1,z.2+r.2+7)
    else (none,z.2+5)
termination_by g-hi
decreasing_by simp only [z] at *; omega

def Minimum (a : Nat → Nat) (g : Nat) : Option Nat → Prop
  | none => ∀ k, ¬Within a k g
  | some k => Within a k g ∧ ∀ m, Within a m g → k ≤ m

theorem stuck (a : Nat → Nat) (g h : Nat) (hg : h < g)
    (stop : ∀ i ≤ h, i+a i ≤ h) : ∀ k, ¬Within a k g := by
  have bound (k j : Nat) (hj : Within a k j) : j ≤ h := by
    induction k generalizing j with
    | zero => simp [Within] at hj;omega
    | succ k ih =>
      rw [Within] at hj
      rcases hj with hj|⟨i,hi,_,he⟩
      · exact ih _ hj
      · exact Nat.le_trans he (stop i (ih _ hi))
  exact fun k hk => Nat.not_le_of_lt hg (bound k g hk)

theorem invariant (a : Nat → Nat) (g lo hi k : Nat) (le : lo ≤ hi)
    (past : ∀ i < lo, i+a i ≤ hi) (now : ∀ j, Within a k j ↔ j ≤ hi)
    (minimal : ∀ m, Within a m g → k ≤ m) :
    Minimum a g (layers a g lo hi k).1 ∧ (layers a g lo hi k).2 ≤ 17*(g-lo)+3 := by
  rw [layers]
  split
  · rename_i h
    exact ⟨⟨(now g).mpr h,minimal⟩,by simp⟩
  · rename_i h
    obtain ⟨e,b⟩ := expansion a lo hi (hi+1-lo)
    let z := extend a lo hi (hi+1-lo)
    have hle : hi ≤ z.1 := (b hi).mpr (.inl (by omega))
    have next : ∀ i < hi+1, i+a i ≤ z.1 := by
      intro i hi'
      by_cases hl : i < lo
      · exact Nat.le_trans (past i hl) hle
      · exact (b _).mpr (.inr ⟨i,by omega,by omega,by omega⟩)
    simp only
    split
    · rename_i hz
      have inc : hi < z.1 := hz
      have nr : ∀ j, Within a (k+1) j ↔ j ≤ z.1 := by
        intro j
        rw [Within,now]
        constructor
        · rintro (hj|⟨i,hi',_,hj⟩)
          · omega
          · exact Nat.le_trans hj (next i (Nat.lt_succ_of_le ((now i).mp hi')))
        · intro hj
          rcases (b j).mp hj with hb|⟨i,il,iu,ij⟩
          · exact .inl hb
          · by_cases he : j ≤ hi
            · exact .inl he
            · exact .inr ⟨i,(now i).mpr (by omega),by omega,ij⟩
      have mn : ∀ m, Within a m g → k+1 ≤ m := by
        intro m hm
        have := minimal m hm
        by_cases he : k = m
        · subst m; exact False.elim (h ((now g).mp hm))
        · omega
      obtain ⟨p,w⟩ := invariant a g (hi+1) z.1 (k+1) inc next nr mn
      refine ⟨p,?_⟩
      change z.2+(layers a g (hi+1) z.1 (k+1)).2+7 ≤ _
      change z.2 = _ at e
      omega
    · rename_i hz
      have upper : z.1 ≤ hi := Nat.le_of_not_gt hz
      refine ⟨stuck a g hi (by omega) (fun i hi' => Nat.le_trans (next i (by omega)) upper),?_⟩
      change (extend a lo hi (hi+1-lo)).2+5 ≤ _
      omega
termination_by g-lo
decreasing_by omega

def solve (a : Nat → Nat) (g : Nat) := layers a g 0 0 0
end Hot100.Jumps
namespace Hot100
open Jumps
theorem P45.verified (a : Nat → Nat) (g : Nat) :
    Minimum a g (solve a g).1 ∧ (solve a g).2 ≤ 17*g+3 := by
  simpa [solve] using invariant a g 0 0 0 (by decide) (by simp) (by simp [Within]) (by simp)
def P55.fast (a : Nat → Nat) (g : Nat) := ((solve a g).1.isSome,(solve a g).2+1)
theorem P55.verified (a : Nat → Nat) (g : Nat) :
    ((P55.fast a g).1 = true ↔ ∃ k, Within a k g) ∧ (P55.fast a g).2 ≤ 17*g+4 := by
  obtain ⟨h,w⟩ := P45.verified a g
  simp only [P55.fast]
  refine ⟨?_,by omega⟩
  cases e : (solve a g).1 with
  | none => simp [e,Minimum] at h; simp [h]
  | some k => rw [e] at h; exact ⟨fun _ => ⟨k,h.1⟩,fun _ => rfl⟩
#guard (solve (fun i => #[2,3,1,1,4][i]?.getD 0) 4).1 == some 2
#guard (P55.fast (fun i => #[3,2,1,0,4][i]?.getD 0) 4).1 == false
end Hot100
