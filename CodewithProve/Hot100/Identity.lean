import CodewithProve.Hot100.Tortoise
namespace Hot100
namespace P287
open Floyd Duplicate

def chain (x : Input n) : Chain :=
  ⟨0,fun i => if h : i < n+1 then (x ⟨i,h⟩).toNat else 0⟩

theorem range_ok (x : Input n) (d : Int) (h : Duplicate.valid x d) (j : Nat) :
    path (chain x) j < n+1 := by
  induction j with
  | zero => simp [path,chain]
  | succ j ih =>
    obtain ⟨lo,hi⟩ := h.1 ⟨_,ih⟩
    rw [path]
    change (if hx : path (chain x) j < n+1 then (x ⟨_,hx⟩).toNat else 0) < _
    rw [dite_eq_left ih];omega

theorem step (x : Input n) (d : Int) (h : Duplicate.valid x d) (j : Nat) :
    x ⟨_,range_ok x d h j⟩ = (path (chain x) (j+1) : Int) := by
  have hi := range_ok x d h j
  have lo := (h.1 ⟨_,hi⟩).1
  rw [path]
  change _ = Int.ofNat (if hx : path (chain x) j < n+1 then (x ⟨_,hx⟩).toNat else 0)
  rw [dite_eq_left hi,Int.ofNat_eq_natCast];omega

def fast (x : Input n) := detect (chain x) (n+1)
theorem verified (x : Input n) (d : Int) (h : Duplicate.valid x d) :
    ((fast x).1 : Int) = d ∧ (fast x).2 ≤ 14*(n+1)+6 := by
  obtain ⟨m,p,b,hp⟩ := Floyd.finite _ _ (range_ok x d h)
  obtain ⟨e,w⟩ := detects hp _ b
  have hpos := hp.positive
  unfold fast
  rw [e]
  refine ⟨h.2.2 _ ?_,w⟩
  have eq := hp.closes
  have z := step x d h (m+p-1)
  rw [show m+p-1+1 = m+p by omega,← eq] at z
  have ne : 0 < m := by
    have lo := (h.1 ⟨_,range_ok x d h (m+p-1)⟩).1
    by_cases he : m = 0
    · subst m
      have : path (chain x) 0 = 0 := rfl
      omega
    · omega
  have y := step x d h (m-1)
  rw [show m-1+1 = m by omega] at y
  refine ⟨⟨_,range_ok x d h (m-1)⟩,⟨_,range_ok x d h (m+p-1)⟩,?_,y,z⟩
  intro q
  exact hp.simple (m-1) (m+p-1) (by omega) (by omega) (congrArg Fin.val q)
#guard (fast (n:=4) (fun i => #[1,3,4,2,2][i.val]?.getD 0)).1 == 2
end P287

namespace P138
abbrev Nodes := List (Int × Option Nat)
-- Source node i maps to base+i. Both lists encode the next edges by
-- order. The theorem checks random edges and separation of all addresses.
theorem verified (a : Nodes) (base : Nat) (fresh : a.length ≤ base)
    (safe : ∀ x j, (x,some j) ∈ a → j < a.length) :
    let b := (run a base).1
    b.length = a.length ∧
    (∀ i < a.length, a.length ≤ base+i ∧ base+i < base+b.length ∧
      b[i]? = a[i]?.map (fun y => (y.1,y.2.map (base+·)))) ∧
    (∀ x k, (x,some k) ∈ b → base ≤ k ∧ k < base+b.length) ∧
    (∀ i j : Nat, base+i = base+j → i = j) ∧ (run a base).2 = a.length := by
  simp only [correct,domain,List.length_map,cost]
  refine ⟨trivial,?_,?_,by intros;omega,trivial⟩
  · intro i hi
    exact ⟨by omega,by omega,List.getElem?_map⟩
  · intro x k hk
    obtain ⟨⟨v,r⟩,hv,e⟩ := List.mem_map.mp hk
    cases r <;> simp [value] at e
    rcases e with ⟨rfl,rfl⟩
    have := safe _ _ hv
    omega
end P138
end Hot100
