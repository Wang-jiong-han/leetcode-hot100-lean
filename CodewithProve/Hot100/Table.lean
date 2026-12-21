import CodewithProve.Hot100.Ancestor
namespace Hot100.DP
-- Coordinates count remaining rows and columns. A rule receives the
-- two coordinates, then the lower, right, and diagonal neighbors.
abbrev Rule := Nat → Nat → Nat → Nat → Nat → Nat
def tab (f : Nat → Nat) : Nat → List Nat
  | 0 => [f 0]
  | n+1 => f (n+1) :: tab f n

def line (s : Rule) (i : Nat) : Nat → List Nat → List Nat × Nat
  | 0,up => ([s i 0 (up.headD 0) 0 0],12)
  | j+1,up =>
    let r := line s i j up.tail
    let z := s i (j+1) (up.headD 0) (r.1.headD 0) (up.tail.headD 0)
    (z::r.1,r.2+20)

def grid (s : Rule) (n : Nat) : Nat → List Nat × Nat
  | 0 => line s 0 n []
  | i+1 =>
    let r := grid s n i
    let t := line s (i+1) n r.1
    (t.1,r.2+t.2+4)

def solve (s : Rule) (m n : Nat) :=
  let r := grid s n m
  (r.1.headD 0,r.2+2)

structure Law (s : Rule) (f : Nat → Nat → Nat) : Prop where
  zero : s 0 0 0 0 0 = f 0 0
  top : ∀ j, s 0 (j+1) 0 (f 0 j) 0 = f 0 (j+1)
  edge : ∀ i, s (i+1) 0 (f i 0) 0 0 = f (i+1) 0
  body : ∀ i j, s (i+1) (j+1) (f i (j+1)) (f (i+1) j) (f i j) = f (i+1) (j+1)

@[simp] theorem hd (f : Nat → Nat) (j : Nat) : (tab f j).headD 0 = f j := by
  cases j <;> rfl

theorem table (s : Rule) (f : Nat → Nat → Nat) (h : Law s f) (m n : Nat) :
    solve s m n = (f m n,(m+1)*(20*n+16)-2) := by
  have top (j : Nat) : line s 0 j [] = (tab (f 0) j,20*j+12) := by
    induction j with
    | zero => simp [line,tab,h.zero]
    | succ j ih => rw [line,List.tail_nil,ih,tab]; simp only [hd,List.headD_nil,h.top]; simp; omega
  have step (i j : Nat) :
      line s (i+1) j (tab (f i) j) = (tab (f (i+1)) j,20*j+12) := by
    induction j with
    | zero => simp [line,tab,h.edge]
    | succ j ih => rw [line,tab,tab]; simp only [List.tail_cons,ih,List.headD_cons,hd,h.body];simp;omega
  have rows (i : Nat) :
      (grid s n i).1 = tab (f i) n ∧ (grid s n i).2 + 4 = (i+1)*(20*n+16) := by
    induction i with
    | zero => simp [grid,top]
    | succ i ih =>
      rw [grid,Nat.add_mul (i+1) 1,Nat.one_mul]
      simp only [ih.1,step]; exact ⟨trivial,by omega⟩
  obtain ⟨e,w⟩ := rows m
  simp only [solve,e,hd];simp;omega
end Hot100.DP
