import CodewithProve.Hot100.WordGrid
namespace Hot100.P3
abbrev Text := List Char
structure Window where
  pos : Std.HashMap Char Nat
  size : Nat
  span : Nat
  best : Nat
  cost : Nat
def distance (w : Window) (c : Char) := w.size - w.pos[c]?.getD 0

-- Right-to-left dual of the last-seen algorithm. Positions are measured
-- from the right, avoiding any updates to old entries.
def sweep : Text → Window
  | [] => ⟨∅,0,0,0,3⟩
  | c::cs =>
    let w := sweep cs
    let n := min (distance w c) w.span + 1
    ⟨w.pos.insert c (w.size+1),w.size+1,n,max n w.best,w.cost+14⟩

theorem lookup (s : Text) :
    (sweep s).size = s.length ∧ (sweep s).cost = 14*s.length+3 ∧
    ∀ c, (sweep s).pos[c]?.getD 0 = s.length-s.idxOf c := by
  induction s with
  | nil => simp [sweep]
  | cons x xs ih =>
    simp only [sweep,ih.1,ih.2.1,List.length_cons,Std.HashMap.getElem?_insert,List.idxOf_cons]
    refine ⟨trivial,by omega,?_⟩
    intro c; by_cases he : x = c <;> simp [he,ih.2.2] <;> omega

theorem before (s p : Text) (h : p <+: s) (x : Char) : x ∉ p ↔ p.length ≤ s.idxOf x := by
  obtain ⟨r,rfl⟩ := h
  rw [List.idxOf_append]
  by_cases e : x ∈ p
  · have := List.idxOf_lt_length_iff.mpr e
    simp [e];omega
  · simp [e]

theorem longestPrefix (s : Text) :
    (sweep s).span ≤ s.length ∧ (s.take (sweep s).span).Nodup ∧
    ∀ p : Text, p <+: s → p.Nodup → p.length ≤ (sweep s).span := by
  induction s with
  | nil => simp [sweep]
  | cons x xs ih =>
    have dist : distance (sweep xs) x = xs.idxOf x := by
      simp only [distance,(lookup xs).1,(lookup xs).2.2]
      have := List.idxOf_le_length (l:=xs) (a:=x)
      omega
    let n := min (xs.idxOf x) (sweep xs).span
    have hn : n ≤ (sweep xs).span ∧ n ≤ xs.idxOf x := ⟨Nat.min_le_right ..,Nat.min_le_left ..⟩
    have e : (sweep (x::xs)).span = n+1 := by simp [sweep,dist,n]
    rw [e,List.length_cons,List.take_succ_cons,List.nodup_cons]
    refine ⟨by omega,⟨(before _ _ (List.take_prefix n xs) x).mpr (by simp;omega),
      (List.take_prefix_take_left hn.1).sublist.nodup ih.2.1⟩,?_⟩
    intro p hp hd
    rcases List.prefix_cons_iff.mp hp with rfl|⟨r,rfl,hr⟩
    · simp
    obtain ⟨ne,d⟩ := List.nodup_cons.mp hd
    have := (before _ _ hr x).mp ne
    have := ih.2.2 r hr d
    rw [List.length_cons];unfold n;omega

theorem optimumWindow (s : Text) :
    (∃ p : Text, p <:+: s ∧ p.Nodup ∧ p.length = (sweep s).best) ∧
    ∀ p : Text, p <:+: s → p.Nodup → p.length ≤ (sweep s).best := by
  induction s with
  | nil => simp [sweep]
  | cons x xs ih =>
    obtain ⟨l,d,b⟩ := longestPrefix (x::xs)
    have e : (sweep (x::xs)).best = max (sweep (x::xs)).span (sweep xs).best := rfl
    rw [e]
    constructor
    · obtain ⟨p,hp,hd,he⟩ := ih.1
      rw [Nat.max_def];split
      · exact ⟨p,List.infix_cons_iff.mpr (.inr hp),hd,he⟩
      · exact ⟨_,List.infix_cons_iff.mpr (.inl (List.take_prefix ..)),d,by rw [List.length_take,Nat.min_eq_left l]⟩
    · intro p hp hd
      rcases List.infix_cons_iff.mp hp with h|h
      · exact Nat.le_trans (b p h hd) (Nat.le_max_left ..)
      · exact Nat.le_trans (ih.2 p h hd) (Nat.le_max_right ..)

theorem verified (s : Text) :
    (∃ p : Text, p <:+: s ∧ p.Nodup ∧ p.length = (sweep s).best) ∧
    (∀ p : Text, p <:+: s → p.Nodup → p.length ≤ (sweep s).best) ∧
    (sweep s).cost = 14*s.length+3 :=
  ⟨(optimumWindow s).1,(optimumWindow s).2,(lookup s).2.1⟩
#guard (sweep "abba".toList).best == 2
end Hot100.P3
