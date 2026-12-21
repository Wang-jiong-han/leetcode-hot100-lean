import CodewithProve.Hot100.Extrema
namespace Hot100.P152
open Py

-- Read from the end of the processed input. A nonempty prefix of the
-- reversed list is exactly a nonempty suffix of the original.
def starts (a : List Int) (v : Int) :=
  ∃ b r : List Int, a = b ++ r ∧ b ≠ [] ∧ b.prod = v
def inside (a : List Int) (v : Int) :=
  ∃ l b r : List Int, a = l ++ b ++ r ∧ b ≠ [] ∧ b.prod = v

theorem starts_cons (a : List Int) (x v : Int) :
    starts (x::a) v ↔ v = x ∨ ∃ w, starts a w ∧ v = w*x := by
  constructor
  · rintro ⟨b,r,e,hb,rfl⟩
    cases b with
    | nil => contradiction
    | cons y b =>
      simp at e
      by_cases he : b = []
      · simp [he,e.1]
      · exact .inr ⟨b.prod,⟨b,r,e.2,he,rfl⟩,by simp [e.1,Int.mul_comm]⟩
  · rintro (rfl|⟨w,⟨b,r,e,_,hw⟩,rfl⟩)
    · exact ⟨[v],a,rfl,by simp,by simp⟩
    · exact ⟨x::b,r,by simp [e],by simp,by simp [hw,Int.mul_comm]⟩

theorem inside_cons (a : List Int) (x v : Int) :
    inside (x::a) v ↔ starts (x::a) v ∨ inside a v := by
  constructor
  · rintro ⟨l,b,r,e,hb,rfl⟩
    cases l with
    | nil => exact .inl ⟨b,r,e,hb,rfl⟩
    | cons y l =>
      simp at e
      exact .inr ⟨l,b,r,by simpa using e.2,hb,rfl⟩
  · rintro (⟨b,r,e,hb,h⟩|⟨l,b,r,e,hb,h⟩)
    · exact ⟨[],b,r,e,hb,h⟩
    · exact ⟨x::l,b,r,by simp only [List.cons_append,e],hb,h⟩

def Span (p : Int → Prop) (l h : Int) :=
  p l ∧ p h ∧ ∀ u, p u → l ≤ u ∧ u ≤ h

theorem scale (a : List Int) (x l h : Int) (s : Span (starts a) l h) :
    Span (starts (x::a)) (min (min x (l*x)) (h*x)) (max (max x (l*x)) (h*x)) := by
  obtain ⟨pl,ph,u⟩ := s
  have a1 : starts (x::a) x := (starts_cons ..).mpr (.inl rfl)
  have a2 : starts (x::a) (l*x) := (starts_cons ..).mpr (.inr ⟨l,pl,rfl⟩)
  have a3 : starts (x::a) (h*x) := (starts_cons ..).mpr (.inr ⟨h,ph,rfl⟩)
  refine ⟨?_,?_,?_⟩
  · have e : ∀ y z, starts (x::a) y → starts (x::a) z → starts (x::a) (min y z) := by
      intro y z hy hz
      by_cases g : y ≤ z
      · rwa [Int.min_eq_left g]
      · rwa [Int.min_eq_right (by omega)]
    exact e _ _ (e _ _ a1 a2) a3
  · have e : ∀ y z, starts (x::a) y → starts (x::a) z → starts (x::a) (max y z) := by
      intro y z hy hz
      by_cases g : y ≤ z
      · rwa [Int.max_eq_right g]
      · rwa [Int.max_eq_left (by omega)]
    exact e _ _ (e _ _ a1 a2) a3
  · intro v hv
    rcases (starts_cons ..).mp hv with rfl|⟨w,hw,rfl⟩
    · omega
    obtain ⟨lo,hi⟩ := u w hw
    by_cases g : 0 ≤ x
    · have := Int.mul_le_mul_of_nonneg_right lo g
      have := Int.mul_le_mul_of_nonneg_right hi g
      omega
    · have := Int.mul_le_mul_of_nonpos_right lo (show x ≤ 0 by omega)
      have := Int.mul_le_mul_of_nonpos_right hi (show x ≤ 0 by omega)
      omega

theorem invariant (a : Int) (xs : List Int) :
    let s := xs.foldl code152.step (code152.start a).1
    Span (starts (a::xs).reverse) s.1 s.2.1 ∧ P53.IsMax (inside (a::xs).reverse) s.2.2 := by
  induction xs using snocInd with
  | nil =>
    change Span (starts [a]) a a ∧ P53.IsMax (inside [a]) a
    have s : ∀ v, starts [a] v ↔ v = a := by intro v; rw [starts_cons]; simp [starts]
    have t : ∀ v, inside [a] v ↔ v = a := by
      intro v
      rw [inside_cons,s]
      simp [inside]
    simp [Span,P53.IsMax,s,t]
  | push xs x ih =>
    let z := (a::xs).reverse
    let r := xs.foldl code152.step (code152.start a).1
    change Span (starts z) r.1 r.2.1 ∧ P53.IsMax (inside z) r.2.2 at ih
    let l := min (min x (r.1*x)) (r.2.1*x)
    let h := max (max x (r.1*x)) (r.2.1*x)
    have s : Span (starts (x::z)) l h := scale z x _ _ ih.1
    rw [← List.cons_append,List.reverse_append,List.foldl_append]
    change Span (starts (x::z)) l h ∧ P53.IsMax (inside (x::z)) (max r.2.2 h)
    refine ⟨s,?_,?_⟩
    · rw [inside_cons]
      by_cases e : r.2.2 ≤ h
      · rw [Int.max_eq_right e]; exact .inl s.2.1
      · rw [Int.max_eq_left (by omega)]; exact .inr ih.2.1
    · intro v hv
      rcases (inside_cons ..).mp hv with h'|h'
      · have := (s.2.2 v h').2; omega
      · have := ih.2.2 v h'; omega

theorem rev (a : List Int) (v : Int) : inside a v → inside a.reverse v := by
  rintro ⟨l,b,r,rfl,h,rfl⟩
  exact ⟨r.reverse,b.reverse,l.reverse,by simp,by simpa using h,by simp⟩

theorem source (a : Int) (xs : List Int) :
    P53.IsMax (inside (a::xs)) (code152.run a xs).1 ∧
    (code152.run a xs).2 ≤ xs.length*28+11 := by
  rw [Program.value]
  obtain ⟨hm,hu⟩ := (invariant a xs).2
  have hv := rev _ _ hm
  rw [List.reverse_reverse] at hv
  exact ⟨⟨hv,fun v h => hu v (rev _ _ h)⟩,code152.time ..⟩
#guard (code152.run (-2) [3,-4]).1 == 24
end Hot100.P152
