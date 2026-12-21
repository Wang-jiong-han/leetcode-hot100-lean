import CodewithProve.Hot100.Flood
namespace Hot100.Net
abbrev Grid := Nat → Nat
def graph (a : Grid) (n w x : Nat) :=
  (P79.moves w n x).filter fun y => a y != 0

theorem graph_ok (a : Grid) (n w : Nat) : Local (graph a n w) n := by
  refine ⟨fun x => Nat.le_trans (List.length_filter_le ..) (P79.degree ..),?_⟩
  intro x y h
  exact ((P79.adjacent_iff ..).mp (List.mem_filter.mp h).1).1

def seeds (a : Grid) (n : Nat) := (List.range n).filter fun x => a x == 2
def land (a : Grid) (n : Nat) := (List.range n).filter fun x => a x != 0
def initial (a : Grid) (n : Nat) := (indexSet (seeds a n)).1
theorem seeded (a : Grid) (n i : Nat) : i ∈ initial a n ↔ i < n ∧ a i = 2 := by
  rw [initial,(index_ok _).1];simp [seeds]
theorem active (a : Grid) (n i : Nat) : i ∈ land a n ↔ i < n ∧ a i ≠ 0 := by
  simp [land]
theorem small (a : Grid) (n : Nat) : (land a n).length ≤ n :=
  Nat.le_trans (List.length_filter_le ..) (by simp)

theorem starts (a : Grid) (n w : Nat) :
    Inside (initial a n) n ∧ Pending (graph a n w) (initial a n) (seeds a n) := by
  have h := (index_ok (seeds a n)).1
  exact ⟨fun i hi => ((seeded ..).mp hi).1,fun x hx => (h x).mpr hx,
    fun x hx ne => False.elim (ne ((h x).mp hx))⟩
end Hot100.Net

namespace Hot100.P994
open Net
-- A cell is infected at minute zero iff it is initially rotten.
-- A later infection requires an occupied neighbor reached a minute earlier.
def Infected (a : Grid) (n w : Nat) : Nat → Nat → Prop
  | 0,i => i < n ∧ a i = 2
  | k+1,i => Infected a n w k i ∨
    (a i ≠ 0 ∧ ∃ j, Infected a n w k j ∧ P79.near w n j i)
theorem minutes (a : Grid) (n w k i : Nat) :
    grow (graph a n w) (initial a n) k i ↔ Infected a n w k i := by
  induction k generalizing i with
  | zero => exact seeded ..
  | succ k ih =>
    rw [grow,Infected]
    simp only [ih,graph,List.mem_filter,P79.adjacent_iff,bne_iff_ne]
    grind

def AllRotten (a : Grid) (n w k : Nat) := ∀ i ∈ land a n, Infected a n w k i
def fast (a : Grid) (m w : Nat) :=
  let n := m*w
  let z := flood (graph a n w) (initial a n) (seeds a n) (n+1)
  (if (land a n).all (fun i => z.seen.contains i) then (z.depth : Int) else -1,
    z.time+40*n+10)
theorem verified (a : Grid) (m w : Nat) :
    (((fast a m w).1 = -1 ∧ ∀ k, ¬AllRotten a (m*w) w k) ∨
      (∃ k : Nat, (fast a m w).1 = (k:Int) ∧ AllRotten a (m*w) w k ∧
        ∀ j, AllRotten a (m*w) w j → k ≤ j)) ∧
    (fast a m w).2 ≤ 232*(m*w)+22 := by
  let n := m*w
  let g := graph a n w
  let z := flood g (initial a n) (seeds a n) (n+1)
  have d : Done g (initial a n) (seeds a n) n z := finish g (graph_ok ..) _ _
    (starts a n w).1 (starts a n w).2 _ (by omega)
  have l := bounded d.inside
  have b : (seeds a n).length ≤ n := Nat.le_trans (List.length_filter_le ..) (by simp)
  have c := d.cost
  have valid (k i : Nat) (h : Infected a n w k i) : i ∈ land a n := by
    rw [active]
    induction k generalizing i with
    | zero => rw [Infected] at h;omega
    | succ k ih =>
      rw [Infected] at h
      rcases h with e|⟨ne,j,_,adj⟩
      · exact ih _ e
      · exact ⟨adj.1,ne⟩
  change (((if (land a n).all (fun i => z.seen.contains i) then (z.depth : Int) else -1) = _ ∧ _) ∨ _) ∧
    z.time+40*n+10 ≤ 232*n+22
  refine ⟨?_,by omega⟩
  simp only [fast]
  by_cases h : (land a n).all (fun i => z.seen.contains i) = true
  · have hs := h
    simp only [List.all_eq_true,Std.HashSet.contains_iff_mem] at hs
    refine .inr ⟨z.depth,ite_eq_left h,fun i hi => (minutes ..).mp (d.reached _ (hs i hi)),?_⟩
    intro j hj
    exact d.first j (fun x hx => (minutes ..).mpr (hj x (valid _ _ ((minutes ..).mp (d.reached _ hx)))))
  · refine .inl ⟨ite_eq_right h,?_⟩
    intro k hk
    apply h
    rw [List.all_eq_true]
    exact fun x hx => Std.HashSet.contains_iff_mem.mpr
      (stays d.old d.closed k x ((minutes ..).mpr (hk _ hx)))
#guard (fast (fun i => #[2,1,1,1,1,0,0,1,1][i]?.getD 0) 3 3).1 == 4
end Hot100.P994
