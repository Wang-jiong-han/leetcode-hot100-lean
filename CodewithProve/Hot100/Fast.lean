import CodewithProve.Hot100.Bounds
namespace Hot100

namespace P53
-- Kadane from right to left. Prefix may be empty; best must be nonempty.
structure Summary where
  pref : Int
  best : Option Int
  reads : Nat

def kadane : List Int → Summary
  | [] => ⟨0,none,0⟩
  | x::xs =>
    let r := kadane xs
    let v := x+r.pref
    ⟨max 0 v,some (max v (r.best.getD v)),r.reads+1⟩

def PrefixSum (xs : List Int) (v : Int) :=
  ∃ b r : List Int, xs = b ++ r ∧ b.sum = v

def Segment (xs : List Int) (v : Int) :=
  ∃ l b r : List Int, xs = l ++ b ++ r ∧ b ≠ [] ∧ b.sum = v

def IsMax (p : Int → Prop) (v : Int) := p v ∧ ∀ w, p w → w ≤ v

theorem prefix_max (a : List Int) : IsMax (PrefixSum a) (kadane a).pref := by
  induction a with
  | nil => simp [IsMax,PrefixSum,kadane]
  | cons x xs ih =>
    obtain ⟨⟨b,r,e,s⟩,h⟩ := ih
    simp only [kadane]
    constructor
    · by_cases hn : x+(kadane xs).pref ≤ 0
      · rw [Int.max_eq_left hn]
        exact ⟨[],x::xs,rfl,rfl⟩
      · rw [Int.max_eq_right (by omega)]
        exact ⟨x::b,r,by simp [← e],by simp [s]⟩
    · rintro w ⟨t,u,eq,rfl⟩
      cases t with
      | nil => simp; omega
      | cons y ys =>
        simp only [List.cons_append,List.cons.injEq] at eq
        have := h _ ⟨ys,u,eq.2,rfl⟩
        simp only [List.sum_cons]
        omega

theorem segment_cons (x : Int) (xs : List Int) (v : Int) :
    Segment (x::xs) v ↔ (∃ w, PrefixSum xs w ∧ v = x+w) ∨ Segment xs v := by
  constructor
  · rintro ⟨l,b,r,e,hb,rfl⟩
    cases l with
    | nil =>
      cases b with
      | nil => contradiction
      | cons y ys =>
        simp at e
        exact .inl ⟨ys.sum,⟨ys,r,e.2,rfl⟩,by simp [e.1]⟩
    | cons y ys =>
      simp only [List.cons_append,List.cons.injEq] at e
      exact .inr ⟨ys,b,r,e.2,hb,rfl⟩
  · rintro (⟨w,⟨b,r,e,s⟩,rfl⟩ | ⟨l,b,r,e,hb,s⟩)
    · exact ⟨[],x::b,r,by simp [← e],by simp,by simp [s]⟩
    · exact ⟨x::l,b,r,by simp only [List.cons_append,e],hb,s⟩

theorem kadane_correct (xs : List Int) :
    match (kadane xs).best with
    | none => ∀ v, ¬ Segment xs v
    | some v => IsMax (Segment xs) v := by
  induction xs with
  | nil => simp [kadane,Segment]
  | cons x xs ih =>
    obtain ⟨hp,hu⟩ := prefix_max xs
    have here : Segment (x::xs) (x+(kadane xs).pref) :=
      (segment_cons ..).mpr (.inl ⟨_,hp,rfl⟩)
    simp only [kadane]
    cases e : (kadane xs).best with
    | none =>
      rw [e] at ih
      simp only [Option.getD_none,Int.max_self]
      refine ⟨here,?_⟩
      intro v hv
      rcases (segment_cons ..).mp hv with ⟨w,hw,rfl⟩ | h
      · have := hu w hw; omega
      · exact False.elim (ih v h)
    | some m =>
      rw [e] at ih
      obtain ⟨hm,hmax⟩ := ih
      simp only [Option.getD_some]
      constructor
      · by_cases h : m ≤ x+(kadane xs).pref
        · rw [Int.max_eq_left h]; exact here
        · rw [Int.max_eq_right (by omega)]
          exact (segment_cons ..).mpr (.inr hm)
      · intro v hv
        rcases (segment_cons ..).mp hv with ⟨w,hw,rfl⟩ | h
        · have := hu w hw; omega
        · have := hmax v h; omega

theorem kadane_cost (xs : List Int) : (kadane xs).reads = xs.length := by
  induction xs <;> simp_all [kadane]

#guard (kadane [-2,-1,-5]).best == some (-1)
#guard (kadane [-2,1,-3,4,-1,2,1,-5,4]).best == some 6
end P53

namespace P35
-- Interval [lo,lo+n). p i means that the key at i is below the target.
def bisect (p : Nat → Bool) (lo n : Nat) : Nat × Nat :=
  if n = 0 then (lo,0) else
    let h := n/2
    let r := if p (lo+h) then bisect p (lo+h+1) (n-h-1) else bisect p lo h
    (r.1,r.2+1)
termination_by n
decreasing_by all_goals omega

theorem bisect_correct (p : Nat → Bool) (lo n k : Nat) (hl : lo ≤ k) (hr : k ≤ lo+n)
    (h : ∀ i, lo ≤ i → i < lo+n → (p i = true ↔ i < k)) :
    (bisect p lo n).1 = k := by
  rw [bisect]
  split
  · simp only; omega
  · simp only
    have hm := h (lo+n/2) (by omega) (by omega)
    split
    · rename_i ht
      have := hm.mp ht
      exact bisect_correct p _ _ k (by omega) (by omega) (fun i l r => h i (by omega) (by omega))
    · rename_i ht
      have : ¬ lo+n/2 < k := fun e => ht (hm.mpr e)
      exact bisect_correct p _ _ k (by omega) (by omega) (fun i l r => h i (by omega) (by omega))
termination_by n
decreasing_by all_goals omega

theorem bisect_cost (p : Nat → Bool) (lo n q : Nat) (h : n < 2^q) :
    (bisect p lo n).2 ≤ q := by
  induction q generalizing lo n with
  | zero =>
    have : n = 0 := by simp at h; omega
    simp [this,bisect]
  | succ q ih =>
    rw [bisect]
    rw [Nat.pow_succ] at h
    split
    · simp
    · simp only
      split <;> exact Nat.succ_le_succ (ih _ _ (by omega))

theorem threshold_optimal (n q : Nat) (h : n < 2^q) :
    (∀ p lo, (bisect p lo n).2 ≤ q) ∧
    (∀ q' (t : Binary Nat Nat q'), (∀ i ≤ n, t.eval (2*i) = i) → n+1 ≤ 2^q') :=
  ⟨fun p lo => bisect_cost p lo n q h, fun _ _ ht => lower _ ht⟩

#guard bisect (fun i => decide ([1,3,5,6].getD i 0 < 2)) 0 4 == (1,3)
end P35
end Hot100
