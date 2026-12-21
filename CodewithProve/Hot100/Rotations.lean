import CodewithProve.Hot100.Bisection
namespace Hot100

-- Strict increasing runs [0,p) and [p,n); every key of the second
-- run is smaller than every key of the first. p = 0 is allowed.
def Rotated (a : AtKey) (n p : Nat) :=
  p < n ∧ ∀ i j, i < j → j < n →
    if i < p ∧ p ≤ j then a j < a i else a i < a j

namespace P153
def locate (a : AtKey) (l r : Nat) : Nat × Nat :=
  if l < r then
    let m := (l+r)/2
    let z := if a m > a r then locate a (m+1) r else locate a l m
    (z.1,z.2+10)
  else (l,2)
termination_by r-l
decreasing_by all_goals omega

theorem locate_ok (a : AtKey) (n p l r : Nat) (h : Rotated a n p)
    (hl : l ≤ p) (hr : p ≤ r) (hn : r < n)
    (q : Nat) (hq : r-l < 2^q) : (locate a l r).1 = p ∧ (locate a l r).2 ≤ 10*q+2 := by
  induction q generalizing l r with
  | zero =>
    simp at hq
    rw [locate,ite_eq_right (by omega)]
    simp; omega
  | succ q ih =>
    rw [Nat.pow_succ] at hq
    rw [locate]
    split
    · simp only
      have hm := h.2 ((l+r)/2) r (by omega) hn
      split
      · have hp : (l+r)/2 < p := by grind
        have := ih ((l+r)/2+1) r (by omega) hr hn (by omega)
        omega
      · have hp : p ≤ (l+r)/2 := by grind
        have := ih l ((l+r)/2) hl hp (by omega) (by omega)
        omega
    · simp only; omega

def fast (a : AtKey) (n : Nat) :=
  let v := locate a 0 (n-1)
  (a v.1,v.2+3)

theorem verified (a : AtKey) (n p q : Nat) (h : Rotated a n p) (hq : n-1 < 2^q) :
    (∃ i < n, a i = (fast a n).1) ∧ (∀ j < n, (fast a n).1 ≤ a j) ∧
    (fast a n).2 ≤ 10*q+5 := by
  have hp := h.1
  have b := locate_ok a n p 0 (n-1) h (by omega) (by omega) (by omega) q (by omega)
  simp only [fast,b.1]
  refine ⟨⟨p,hp,rfl⟩,?_,by omega⟩
  intro j hj
  by_cases h1 : j < p
  · have := h.2 j p h1 hp; grind
  · by_cases h2 : j = p
    · subst j; omega
    · have := h.2 p j (by omega) hj; grind

#guard (fast (fun i => #[3,4,5,1,2][i]?.getD 0) 5).1 == 1
end P153

namespace P33
def left (a : AtKey) (l m r : Nat) (t : Int) :=
  if a l ≤ a m then decide (a l ≤ t ∧ t < a m)
  else !decide (a m < t ∧ t ≤ a r)

theorem side (a : AtKey) (n p l m r i : Nat) (h : Rotated a n p)
    (hl : l ≤ m) (hr : m ≤ r) (hn : r < n) (li : l ≤ i) (ir : i ≤ r)
    (ne : a m ≠ a i) : left a l m r (a i) = true ↔ i < m := by
  have lm : l = m ∨ (if l < p ∧ p ≤ m then a m < a l else a l < a m) := by
    by_cases e : l = m
    · exact .inl e
    · exact .inr (h.2 l m (by omega) (by omega))
  have il : l = i ∨ (if l < p ∧ p ≤ i then a i < a l else a l < a i) := by
    by_cases e : l = i
    · exact .inl e
    · exact .inr (h.2 l i (by omega) (by omega))
  have ri : i = r ∨ (if i < p ∧ p ≤ r then a r < a i else a i < a r) := by
    by_cases e : i = r
    · exact .inl e
    · exact .inr (h.2 i r (by omega) hn)
  by_cases e : i < m
  · have im := h.2 i m e (by omega)
    have rr := h.2 i r (by omega) hn
    simp [left]
    grind
  · have mi := h.2 m i (by grind) (by omega)
    simp [left]
    grind

def seek (a : AtKey) (l k : Nat) (t : Int) : Int × Nat :=
  if k = 0 then (-1,2) else
    let m := l+(k-1)/2
    if a m = t then (Int.ofNat m,7) else
      let recAns := if left a l m (l+k-1) t then seek a l (m-l) t
        else seek a (m+1) (l+k-m-1) t
      (recAns.1,recAns.2+23)
termination_by k
decreasing_by all_goals omega

def Found (a : AtKey) (l k : Nat) (t v : Int) :=
  (v = -1 ∧ ∀ i, l ≤ i → i < l+k → a i ≠ t) ∨
  ∃ i, l ≤ i ∧ i < l+k ∧ a i = t ∧ v = Int.ofNat i

theorem seek_ok (a : AtKey) (n p l k q : Nat) (t : Int) (h : Rotated a n p)
    (hk : l+k ≤ n) (hq : k < 2^q) :
    Found a l k t (seek a l k t).1 ∧ (seek a l k t).2 ≤ 23*q+2 := by
  induction q generalizing l k with
  | zero =>
    have : k = 0 := by simp at hq; omega
    subst k; simp [seek,Found]; omega
  | succ q ih =>
    rw [Nat.pow_succ] at hq
    rw [seek]
    split
    · refine ⟨.inl ⟨rfl,by intros; omega⟩,by simp only;omega⟩
    · simp only
      split
      · rename_i eq
        exact ⟨.inr ⟨_,by omega,by omega,eq,rfl⟩,by simp only; omega⟩
      · rename_i ne
        let m := l+(k-1)/2
        have whereHit (i : Nat) (li : l ≤ i) (ir : i < l+k) (v : a i = t) :
            left a l m (l+k-1) t = true ↔ i < m := by
          subst t
          unfold m; apply side a n p _ _ _ _ h <;> omega
        split
        · rename_i he
          obtain ⟨g,b⟩ := ih l (m-l) (by unfold m; omega) (by unfold m; omega)
          change Found a l k t (seek a l (m-l) t).1 ∧ (seek a l (m-l) t).2 + 23 ≤ _
          refine ⟨?_,by omega⟩
          rcases g with ⟨v,hv⟩|⟨i,lo,up,e,hv⟩
          · refine .inl ⟨v,?_⟩
            intro i li ir e
            have := (whereHit i li ir e).mp he
            exact hv i li (by omega) e
          · exact .inr ⟨i,lo,by unfold m at up; omega,e,hv⟩
        · rename_i he
          obtain ⟨g,b⟩ := ih (m+1) (l+k-m-1) (by unfold m; omega) (by unfold m; omega)
          change Found a l k t (seek a (m+1) (l+k-m-1) t).1 ∧
            (seek a (m+1) (l+k-m-1) t).2 + 23 ≤ _
          refine ⟨?_,by omega⟩
          rcases g with ⟨v,hv⟩|⟨i,lo,up,e,hv⟩
          · refine .inl ⟨v,?_⟩
            intro i li ir e
            have hn : ¬ i < m := fun hi => he ((whereHit i li ir e).mpr hi)
            have hne : i ≠ m := by intro hi; subst i; exact ne e
            exact hv i (by omega) (by omega) e
          · exact .inr ⟨i,by unfold m at lo; omega,by omega,e,hv⟩

def fast (a : AtKey) (n : Nat) (t : Int) := seek a 0 n t

theorem verified (a : AtKey) (n p q : Nat) (t : Int) (h : Rotated a n p)
    (hq : n < 2^q) : Found a 0 n t (fast a n t).1 ∧ (fast a n t).2 ≤ 23*q+2 :=
  seek_ok _ _ _ _ _ q _ h (by simp) hq

#guard (fast (fun i => #[4,5,6,7,0,1,2][i]?.getD 0) 7 0).1 == 4
end P33

namespace P240
def stair (a : Nat → Nat → Int) (t : Int) (i h w : Nat) : Bool × Nat :=
  if i ≥ h ∨ w = 0 then (false,3) else
    let v := a i (w-1)
    if v = t then (true,9) else
    let z := if v > t then stair a t i h (w-1) else stair a t (i+1) h w
    (z.1,z.2+12)
termination_by h-i+w
decreasing_by all_goals omega

theorem verified (a : Nat → Nat → Int) (t : Int) (i h w : Nat)
    (sortedRows : ∀ x y z, x < h → y ≤ z → z < w → a x y ≤ a x z)
    (sortedCols : ∀ x y z, z < w → x ≤ y → y < h → a x z ≤ a y z) :
    ((stair a t i h w).1 = true ↔ ∃ r c, i ≤ r ∧ r < h ∧ c < w ∧ a r c = t) ∧
    (stair a t i h w).2 ≤ 12*(h-i+w)+3 := by
  rw [stair]
  split
  · simp only; grind
  · simp only
    split
    · rename_i he
      exact ⟨⟨fun _ => ⟨_,_,by omega,by omega,by omega,he⟩,fun _ => rfl⟩,by simp only; omega⟩
    · rename_i ne
      split
      · rename_i gt
        obtain ⟨e,b⟩ := verified a t i h (w-1)
          (fun x y z hx hy hz => sortedRows x y z hx hy (by omega))
          (fun x y z hz => sortedCols x y z (by omega))
        simp only [e]
        refine ⟨?_,by omega⟩
        constructor
        · rintro ⟨r,c,l,u,g,v⟩; exact ⟨r,c,l,u,by omega,v⟩
        · rintro ⟨r,c,l,u,g,v⟩
          have e := sortedCols i r (w-1) (by omega) l u
          have hc : c ≠ w-1 := by intro eq; subst c; omega
          exact ⟨r,c,l,u,by omega,v⟩
      · rename_i le
        obtain ⟨e,b⟩ := verified a t (i+1) h w sortedRows sortedCols
        simp only [e]
        refine ⟨?_,by omega⟩
        constructor
        · rintro ⟨r,c,l,u,g,v⟩; exact ⟨r,c,by omega,u,g,v⟩
        · rintro ⟨r,c,l,u,g,v⟩
          have e := sortedRows i c (w-1) (by omega) (by omega) (by omega)
          have hr : r ≠ i := by intro eq; subst r; omega
          exact ⟨r,c,by omega,u,g,v⟩
termination_by h-i+w
decreasing_by all_goals omega
#guard (stair (fun i j => Int.ofNat (i+j)) 3 0 2 3).1
end P240
end Hot100
