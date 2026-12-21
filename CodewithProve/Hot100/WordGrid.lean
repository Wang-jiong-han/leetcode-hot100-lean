import CodewithProve.Hot100.Partitions
namespace Hot100.P79
-- Row-major indices. On valid sources the same-row test excludes
-- horizontal wraparound, including one-column boards.
def near (w n u v : Nat) :=
  v < n ∧ (u+w = v ∨ v+w = u ∨ ((u+1 = v ∨ v+1 = u) ∧ u/w = v/w))
def moves (w n u : Nat) :=
  [u+w,u-w,u+1,u-1].filter fun v =>
    decide (v < n ∧ (u+w = v ∨ v+w = u ∨ ((u+1 = v ∨ v+1 = u) ∧ u/w = v/w)))
theorem adjacent_iff (w n u v : Nat) : v ∈ moves w n u ↔ near w n u v := by
  simp [moves,near];omega
theorem degree (w n u : Nat) : (moves w n u).length ≤ 4 :=
  Nat.le_trans (List.length_filter_le ..) (by simp)

abbrev Seen := Std.HashSet Nat
-- A path's required adjacency is expressed independently of enumeration.
inductive Trail (a : Nat → Char) (w n : Nat) : List Char → (Nat → Prop) → List Nat → Prop
  | done (start used) : Trail a w n [] start used
  | step {c cs start used} (v : Nat) : start v → v ∉ used → a v = c →
      Trail a w n cs (near w n v) (v::used) → Trail a w n (c::cs) start used

def dfs (a : Nat → Char) (w n : Nat) : List Char → List Nat → Seen → Bool
  | [],_,_ => true
  | c::cs,s,z => s.any fun v =>
      !(z.contains v) && a v == c && dfs a w n cs (moves w n v) (z.insert v)

theorem paths (a : Nat → Char) (w n : Nat) (s : List Char) (l : List Nat) (z : Seen)
    (start : Nat → Prop) (used : List Nat) (hl : ∀ v, v ∈ l ↔ start v)
    (hz : ∀ v, v ∈ z ↔ v ∈ used) :
    dfs a w n s l z = true ↔ Trail a w n s start used := by
  induction s generalizing l z start used with
  | nil => exact ⟨fun _ => .done _ _,fun _ => rfl⟩
  | cons c cs ih =>
    have recurse (v : Nat) := ih (moves w n v) (z.insert v) (near w n v) (v::used)
      (adjacent_iff w n v) (by intro u;simp [Std.HashSet.mem_insert,hz];grind)
    simp only [dfs,List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,recurse,hl]
    constructor
    · rintro ⟨v,h,⟨e,p⟩,q⟩
      exact .step v h (by simpa [← hz] using e) p q
    · intro h
      cases h with
      | step v t u e p => exact ⟨v,t,⟨by simpa [hz] using u,e⟩,p⟩

-- Upper tariff for DFS with a constant-time membership set. Even if
-- any stops early we charge every tested branch and recursive call.
def work (w n : Nat) : List Char → List Nat → Nat
  | [],_ => 3
  | _::cs,l => 4+ (l.map fun v => 30+work w n cs (moves w n v)).sum

theorem time (w n : Nat) (s : List Char) (l : List Nat) :
    work w n s l ≤ 4 + (50*4^s.length-12)*l.length := by
  induction s generalizing l with
  | nil => simp [work];omega
  | cons c cs ih =>
    have b (v : Nat) : 30+work w n cs (moves w n v) ≤ 50*4^(cs.length+1)-12 := by
      have := ih (moves w n v)
      have le := Nat.mul_le_mul_left (50*4^cs.length-12) (degree w n v)
      have hp : 1 ≤ 4^cs.length := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]
      omega
    rw [work,List.length_cons]
    exact Nat.add_le_add_left (Explore.total l _ _ (Nat.le_refl _) b) _

def fast (a : Nat → Char) (m w : Nat) (s : List Char) :=
  dfs a w (m*w) s (List.range (m*w)) ∅
theorem verified (a : Nat → Char) (m w : Nat) (s : List Char) :
    (fast a m w s = true ↔ Trail a w (m*w) s (· < m*w) []) ∧
    work w (m*w) s (List.range (m*w))+4*(m*w)+2 ≤ 6+50*(m*w)*4^s.length+4*(m*w) := by
  have := time w (m*w) s (List.range (m*w))
  rw [List.length_range] at this
  have le := Nat.mul_le_mul_right (m*w) (Nat.sub_le (50*4^s.length) 12)
  rw [Nat.mul_right_comm 50] at le
  exact ⟨paths _ _ _ _ _ _ _ _ (by simp) (by simp),by omega⟩
#guard fast (fun i => "ABCD".toList.getD i ' ') 2 2 "ABD".toList
#guard !fast (fun i => "ABCD".toList.getD i ' ') 2 2 "ABA".toList
end Hot100.P79
