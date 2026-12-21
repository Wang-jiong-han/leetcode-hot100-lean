import CodewithProve.Hot100.Windows
namespace Hot100.Slide

theorem headHits (x : Char) (s t w : Text) (base cost : Nat) (z : Result)
    (good : Hits s t (base+1) z) (hp : w <+: x::s) (hw : Covers t w)
    (min : ∀ p : Text, p <+: x::s → Covers t p → w.length ≤ p.length) :
    Hits (x::s) t base (prepend base w.length t.length cost z) := by
  have fst : Fits (x::s) t ↔ w.length = t.length := by
    constructor
    · rintro ⟨p,pr,perm⟩
      have l := min p pr (fun y => Nat.le_of_eq (List.perm_iff_count.mp perm.symm y))
      rcases List.prefix_or_prefix_of_prefix hp pr with h|h
      · rw [exact_cover _ _ _ hw perm h,perm.length_eq]
      · have := h.length_le;have := perm.length_eq;omega
    · exact fun e => ⟨w,hp,eq_counts _ _ hw e.symm⟩
  have ne : base ∉ z.hits := fun e => by have := ((good.2 base).mp e).1;omega
  unfold Hits prepend
  simp only
  constructor
  · split <;> simp [ne,good.1]
  intro i
  by_cases h : i = base
  · subst i;split <;> simp [ne,fst] <;> assumption
  by_cases hlt : i < base
  · have hn : i ∉ z.hits := fun e => by have := ((good.2 i).mp e).1;omega
    split <;> simp [h,hn,Nat.not_le_of_lt hlt]
  have e : (x::s).drop (i-base) = s.drop (i-(base+1)) := by
    rw [show i-base = (i-(base+1))+1 by omega,List.drop_succ_cons]
  split <;> simp [h,good.2,e,show base ≤ i by omega,show base+1 ≤ i by omega]

theorem progress (alpha t : Text) (letters : t ⊆ alpha) (ne : t ≠ [])
    (s w tail : Text) (base : Nat) (m : Map) (hm : Represents m w)
    (eq : s = w++tail) (minimal : ∀ p : Text, p <+: s → Covers t p → w.length ≤ p.length) :
    let r := walk alpha (tab t) t.length base s tail m w.length
    Best s t r ∧ Hits s t base r ∧ r.time ≤ (s.length+tail.length)*fee alpha+3 := by
  have empty : ¬Covers t [] := by
    cases t with
    | nil => contradiction
    | cons x xs => intro h; have := h x;simp at this
  cases s with
  | nil =>
    rw [walk]
    obtain ⟨g,h⟩ := noHit [] t empty base 3
    exact ⟨g,h,by simp⟩
  | cons x xs =>
    rw [walk.eq_def]
    simp only
    split
    · rename_i e
      have hw := (checks _ _ _ _ letters hm).mp e
      have pref : w <+: x::xs := ⟨tail,eq.symm⟩
      cases w with
      | nil => contradiction
      | cons a as =>
        obtain ⟨rfl,ex⟩ := List.cons.inj eq
        have hm' : Represents (del m x) as := by
          unfold Represents count at *
          intro y
          by_cases hy : x = y <;> simp [del,count,Std.HashMap.getElem?_insert,hm,hy]
        have min' (p : Text) (hp : p <+: xs) (c : Covers t p) : as.length ≤ p.length := by
          have q : x::p <+: x::xs := by obtain ⟨r,rfl⟩ := hp;exact ⟨r,rfl⟩
          have := minimal (x::p) q (grows c (List.sublist_cons_self ..))
          simpa using this
        obtain ⟨b,h,u⟩ := progress alpha t letters ne xs as tail (base+1) _ hm' ex min'
        refine ⟨headBest _ _ _ _ _ _ _ b pref hw (by simp) minimal,
          headHits _ _ _ _ _ _ _ h pref hw minimal,?_⟩
        simp only [List.length_cons,Nat.add_sub_cancel,show xs.length+1+tail.length =
          xs.length+tail.length+1 by omega,Nat.succ_mul (xs.length+tail.length)]
        omega
    · rename_i e
      have no := mt (checks _ _ _ _ letters hm).mpr e
      cases tail with
      | nil =>
        rw [List.append_nil] at eq
        subst w
        have h := noHit _ _ no base (fee alpha)
        exact ⟨h.1,h.2,by simp only [List.length_cons,List.length_nil,Nat.add_zero,Nat.succ_mul xs.length];omega⟩
      | cons y ys =>
        have hm' : Represents (add m y) (w++[y]) := by
          unfold Represents count at *
          intro v
          by_cases hy : y = v <;> simp [add,count,Std.HashMap.getElem?_insert,hm,hy]
        have min' (p : Text) (hp : p <+: x::xs) (c : Covers t p) :
            (w++[y]).length ≤ p.length := by
          have le := minimal p hp c
          have diff : w.length ≠ p.length := by
            intro he
            have wh : w <+: x::xs := ⟨_,eq.symm⟩
            have ew : w = p := by rw [List.prefix_iff_eq_take.mp wh,he];exact (List.prefix_iff_eq_take.mp hp).symm
            exact no (ew.symm ▸ c)
          simp;omega
        obtain ⟨b,h,u⟩ := progress alpha t letters ne (x::xs) (w++[y]) ys base _ hm'
          (by simpa using eq) min'
        simp only [List.length_append,List.length_singleton] at b h u
        refine ⟨b,h,?_⟩
        rw [List.length_cons (a:=y),← Nat.add_assoc,Nat.succ_mul]
        simp only;omega
termination_by s.length+tail.length
decreasing_by all_goals
  simp
  try rw [show s = _::_ by assumption]
  try rw [show tail = _::_ by assumption]
  simp <;> omega

def scanWindows (alpha s t : Text) := walk alpha (tab t) t.length 0 s s ∅ 0
theorem initial (alpha s t : Text) (letters : t ⊆ alpha) (ne : t ≠ []) :
    let r := scanWindows alpha s t
    Best s t r ∧ Hits s t 0 r ∧ r.time ≤ (s.length+s.length)*fee alpha+3 :=
  progress alpha t letters ne s [] s 0 ∅ (by simp [Represents,count]) rfl (by simp)
def find (alpha s t : Text) :=
  let r := scanWindows alpha s t
  (extract s r,r.hits,r.time+10*t.length+12*s.length+6)

theorem cost (alpha s t : Text) (letters : t ⊆ alpha) (ne : t ≠ []) :
    (find alpha s t).2.2 ≤ (s.length+s.length)*fee alpha+10*t.length+12*s.length+9 := by
  have := (initial alpha s t letters ne).2.2
  simp only [find]; omega
end Hot100.Slide

namespace Hot100
open Slide
theorem P438.verified (alpha s t : Text) (letters : t ⊆ alpha) (ne : t ≠ []) :
    (find alpha s t).2.1.Nodup ∧ (∀ i, i ∈ (find alpha s t).2.1 ↔ Fits (s.drop i) t) ∧
    (find alpha s t).2.2 ≤ (s.length+s.length)*fee alpha+10*t.length+12*s.length+9 := by
  obtain ⟨h,e⟩ := (initial alpha s t letters ne).2.1
  exact ⟨h,fun i => by simpa [find] using e i,Slide.cost _ _ _ letters ne⟩

theorem P76.verified (alpha s t : Text) (letters : t ⊆ alpha) (ne : t ≠ []) :
    (find alpha s t).1 <:+: s ∧
    ((find alpha s t).1 ≠ [] → Covers t (find alpha s t).1) ∧
    (∀ p : Text, p <:+: s → Covers t p →
      (find alpha s t).1 ≠ [] ∧ (find alpha s t).1.length ≤ p.length) ∧
    (find alpha s t).2.2 ≤ (s.length+s.length)*fee alpha+10*t.length+12*s.length+9 := by
  obtain ⟨e,c,b⟩ := (initial alpha s t letters ne).1
  refine ⟨?_,?_,?_,Slide.cost _ _ _ letters ne⟩
  · exact List.infix_iff_prefix_suffix.mpr ⟨_,List.take_prefix ..,List.drop_suffix ..⟩
  · intro h
    apply c
    rw [← e];exact List.length_pos_iff.mpr h
  · intro p hp hc
    have u := b _ hp hc
    simp only [find,← List.length_pos_iff,e]
    exact u
#guard (find "ABC".toList "ADOBECODEBANC".toList "ABC".toList).1 == "BANC".toList
#guard (find "abc".toList "cbaebabacd".toList "abc".toList).2.1 == [0,6]
end Hot100
