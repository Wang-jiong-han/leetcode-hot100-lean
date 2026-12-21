import CodewithProve.Hot100.Collision

namespace Hot100
-- Random access, unit-cost arithmetic. Empty and singleton domains are
-- allowed unless the problem specifically requires a nonempty one.
abbrev AtKey := Nat → Int
def MonotoneOn (a : AtKey) (n : Nat) :=
  ∀ i j, i ≤ j → j < n → a i ≤ a j

def CutAt (p : Nat → Bool) (n k : Nat) :=
  k ≤ n ∧ ∀ i, i < n → (p i = true ↔ i < k)

theorem cut_exists (p : Nat → Bool) (n : Nat)
    (h : ∀ i j, i ≤ j → j < n → p j = true → p i = true) :
    ∃ k, CutAt p n k := by
  induction n with
  | zero => exact ⟨0,by simp [CutAt]⟩
  | succ n ih =>
    by_cases e : p n = true
    · exact ⟨n+1, Nat.le_refl _, fun i hi =>
        ⟨fun _ => hi, fun _ => h i n (by omega) (by omega) e⟩⟩
    · obtain ⟨k,hk,hp⟩ := ih (fun i j l r => h i j l (by omega))
      refine ⟨k,by omega,?_⟩
      intro i hi
      by_cases d : i = n
      · subst i; exact ⟨fun v => False.elim (e v),by omega⟩
      · exact hp i (by omega)

def boundary (p : Nat → Bool) (n : Nat) := P35.bisect p 0 n

theorem boundary_ok (p : Nat → Bool) (n : Nat)
    (h : ∀ i j, i ≤ j → j < n → p j = true → p i = true) :
    CutAt p n (boundary p n).1 := by
  obtain ⟨k,hk,he⟩ := cut_exists p n h
  have e := P35.bisect_correct p 0 n k (Nat.zero_le _) (by omega)
    (by intro i _ hi; exact he i (by omega))
  unfold boundary
  rw [e]
  exact ⟨hk,he⟩

namespace P35
def fast (a : AtKey) (n : Nat) (t : Int) :=
  let b := boundary (fun i => decide (a i < t)) n
  (b.1, 12*b.2+4)

theorem verified (a : AtKey) (n : Nat) (t : Int) (asc : MonotoneOn a n)
    (q : Nat) (hq : n < 2^q) :
    (fast a n t).1 ≤ n ∧
    (∀ i < n, a i < t ↔ i < (fast a n t).1) ∧
    (fast a n t).2 ≤ 12*q+4 := by
  have h := boundary_ok (fun i => decide (a i < t)) n (by
    intro i j l r
    have := asc _ _ l r
    simp; omega)
  unfold fast boundary
  obtain ⟨hk,hp⟩ := h
  refine ⟨hk,fun i hi => by simpa [boundary] using hp i hi,?_⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 12 (bisect_cost _ _ _ q hq)) 4

#guard (fast (fun i => #[1,3,5,6][i]?.getD 0) 4 2).1 == 1
end P35

namespace P34
def fast (a : AtKey) (n : Nat) (t : Int) :=
  let l := boundary (fun i => decide (a i < t)) n
  if l.1 = n ∨ a l.1 ≠ t then ((-1,-1),12*l.2+10)
  else
    let r := boundary (fun i => decide (a i ≤ t)) n
    (((l.1 : Int), (r.1 : Int)-1),12*(l.2+r.2)+14)

def RangeSpec (a : AtKey) (n : Nat) (t : Int) (out : Int × Int) :=
  (out = (-1,-1) ∧ ∀ i < n, a i ≠ t) ∨
  ∃ l r : Nat, out = ((l:Int),(r:Int)) ∧ l ≤ r ∧ r < n ∧
    ∀ i < n, a i = t ↔ l ≤ i ∧ i ≤ r

theorem verified (a : AtKey) (n : Nat) (t : Int) (asc : MonotoneOn a n)
    (q : Nat) (hq : n < 2^q) :
    RangeSpec a n t (fast a n t).1 ∧ (fast a n t).2 ≤ 24*q+14 := by
  let l := boundary (fun i => decide (a i < t)) n
  let r := boundary (fun i => decide (a i ≤ t)) n
  have left : CutAt (fun i => decide (a i < t)) n l.1 := boundary_ok _ _ (by
    intro i j u v; have := asc i j u v; simp; omega)
  have right : CutAt (fun i => decide (a i ≤ t)) n r.1 := boundary_ok _ _ (by
    intro i j u v; have := asc i j u v; simp; omega)
  have lc : l.2 ≤ q := P35.bisect_cost _ _ _ q hq
  have rc : r.2 ≤ q := P35.bisect_cost _ _ _ q hq
  have hl := left.1
  have hr := right.1
  have limits (i : Nat) (hi : i < n) : a i = t ↔ l.1 ≤ i ∧ i < r.1 := by
    have s := left.2 i hi
    have u := right.2 i hi
    simp only [decide_eq_true_eq] at s u
    omega
  change RangeSpec a n t (if l.1 = n ∨ a l.1 ≠ t then ((-1,-1),12*l.2+10)
    else (((l.1 : Int),(r.1 : Int)-1),12*(l.2+r.2)+14)).1 ∧ _
  unfold fast
  change _ ∧ (if l.1 = n ∨ a l.1 ≠ t then ((-1,-1),12*l.2+10)
    else (((l.1 : Int),(r.1 : Int)-1),12*(l.2+r.2)+14)).2 ≤ _
  split
  · rename_i e
    refine ⟨.inl ⟨rfl,?_⟩,by simp only; omega⟩
    intro i hi v
    have ⟨lo,up⟩ := (limits i hi).mp v
    have := (limits l.1 (by omega)).mpr ⟨Nat.le_refl _,by omega⟩
    omega
  · rename_i e
    have h := (limits l.1 (by omega)).mp (by omega)
    refine ⟨.inr ⟨l.1,r.1-1,?_,by omega,by omega,?_⟩,by simp only; omega⟩
    · simp only [Prod.mk.injEq]; exact ⟨trivial,by omega⟩
    · intro i hi
      rw [limits i hi]
      omega

#guard (fast (fun i => #[1,2,2,2,3][i]?.getD 0) 5 2).1 == (1,3)
#guard (fast (fun _ => 0) 0 1).1 == (-1,-1)
end P34

-- Binary search with the early equality branch used by searchMatrix74.
namespace P74
def seek (a : AtKey) (t : Int) (l n : Nat) : Bool × Nat :=
  if n = 0 then (false,2) else
    let m := l+n/2
    let x := a m
    if x = t then (true,10) else
      let r := if x < t then seek a t (m+1) (n-n/2-1) else seek a t l (n/2)
      (r.1,r.2+14)
termination_by n
decreasing_by all_goals omega

theorem seek_spec (a : AtKey) (t : Int) (N l n q : Nat)
    (asc : MonotoneOn a N) (bound : l+n ≤ N) (hq : n < 2^q) :
    ((seek a t l n).1 = true ↔ ∃ i, l ≤ i ∧ i < l+n ∧ a i = t) ∧
    (seek a t l n).2 ≤ 14*q+2 := by
  induction q generalizing l n with
  | zero =>
    have e : n = 0 := by simp at hq; omega
    simp [e,seek]; omega
  | succ q ih =>
    rw [Nat.pow_succ] at hq
    rw [seek]
    split
    · simp_all; omega
    · simp only
      split
      · rename_i he
        exact ⟨⟨fun _ => ⟨l+n/2,by omega,by omega,he⟩,fun _ => rfl⟩,by simp only;omega⟩
      · rename_i ne
        split
        · rename_i lt
          obtain ⟨e,c⟩ := ih (l+n/2+1) (n-n/2-1) (by omega) (by omega)
          simp only [e]
          refine ⟨?_,by omega⟩
          constructor
          · rintro ⟨i,h,g,v⟩; exact ⟨i,by omega,by omega,v⟩
          · rintro ⟨i,h,g,v⟩
            have u : l+n/2 < i := by
              apply Classical.byContradiction
              intro he
              have := asc i (l+n/2) (by omega) (by omega)
              omega
            exact ⟨i,by omega,by omega,v⟩
        · rename_i ge
          obtain ⟨e,c⟩ := ih l (n/2) (by omega) (by omega)
          simp only [e]
          refine ⟨?_,by omega⟩
          constructor
          · rintro ⟨i,h,g,v⟩; exact ⟨i,h,by omega,v⟩
          · rintro ⟨i,h,g,v⟩
            have u : i < l+n/2 := by
              apply Classical.byContradiction
              intro he
              have := asc (l+n/2) i (by omega) (by omega)
              omega
            exact ⟨i,h,u,v⟩

def flat (m : Nat → Nat → Int) (w i : Nat) := m (i/w) (i%w)
def fast (m : Nat → Nat → Int) (h w : Nat) (t : Int) := seek (flat m w) t 0 (h*w)

theorem verified (m : Nat → Nat → Int) (h w : Nat) (t : Int) (hw : 0 < w)
    (asc : MonotoneOn (flat m w) (h*w)) (q : Nat) (hq : h*w < 2^q) :
    ((fast m h w t).1 = true ↔ ∃ i < h, ∃ j < w, m i j = t) ∧
    (fast m h w t).2 ≤ 14*q+2 := by
  obtain ⟨e,c⟩ := seek_spec _ t _ 0 (h*w) q asc (by simp) hq
  refine ⟨e.trans ?_,c⟩
  simp only [Nat.zero_add]
  constructor
  · rintro ⟨i,_,hi,v⟩
    exact ⟨i/w,(Nat.div_lt_iff_lt_mul hw).mpr hi,i%w,Nat.mod_lt _ hw,v⟩
  · rintro ⟨i,hi,j,hj,v⟩
    refine ⟨j+w*i,Nat.zero_le _,?_,?_⟩
    · have := Nat.mul_le_mul_left w hi
      rw [Nat.mul_comm h]
      have he := Nat.mul_le_mul_left w (show i+1 ≤ h by omega)
      rw [Nat.mul_add,Nat.mul_one] at he
      omega
    · simpa [flat,Nat.add_mul_div_left _ _ hw,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj] using v
#guard (fast (fun i j => Int.ofNat (3*i+j)) 4 3 8).1
end P74
end Hot100
