import CodewithProve.Hot100.Choices
namespace Hot100.P51
open P46
abbrev Columns := List Int
abbrev Board := List (List Char)
def columns (n : Nat) := (List.range n).map Int.ofNat
def diag (s : Columns) := s.zipIdx.map (fun (x,i) => x + (i:Int))
def anti (s : Columns) := s.zipIdx.map (fun (x,i) => x - (i:Int))
def safe (s : Columns) := decide (diag s).Nodup && decide (anti s).Nodup
def Solution (n : Nat) (s : Columns) :=
  s.Perm (columns n) ∧ (diag s).Nodup ∧ (anti s).Nodup

def row (n : Nat) (x : Int) :=
  (List.range n).map (fun i : Nat => if (i:Int) = x then 'Q' else '.')
def draw (n : Nat) (s : Columns) := s.map (row n)
theorem marked (n : Nat) (x : Int) (i : Nat) (hi : i < n) :
    (row n x)[i]? = some 'Q' ↔ (i:Int) = x := by
  rw [row,List.getElem?_map,List.getElem?_range hi,Option.map_some]
  split <;> simp_all

theorem draw_inj (n : Nat) (a b : Columns) (ha : a ⊆ columns n) (e : draw n a = draw n b) :
    a = b := by
  unfold draw at e
  induction a generalizing b with
  | nil => simpa using e.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at e
    | cons y ys =>
      obtain ⟨i,hi,hx⟩ := List.mem_map.mp (ha (by simp : x ∈ x::xs))
      have lt := List.mem_range.mp hi
      obtain ⟨eq,he⟩ := List.cons.inj e
      have z := (marked n x i lt).mpr hx
      rw [eq] at z
      have hy := (marked n y i lt).mp z
      rw [hx.symm.trans hy,ih ys (fun v hv => ha (by simp [hv])) he]

-- Permutations enforce the column constraint. Use quadratic list
-- distinctness checks for the two diagonals and charge a full board
-- per candidate, including rejected candidates.
def renderSafe (n : Nat) : List Columns → List Board × Nat
  | [] => ([],2)
  | x::xs =>
    let z := renderSafe n xs
    (if safe x then draw n x::z.1 else z.1,z.2+60*((n+1)*(n+1)))
theorem rendering (n : Nat) (l : List Columns) :
    renderSafe n l = ((l.filter safe).map (draw n),l.length*(60*((n+1)*(n+1)))+2) := by
  induction l with
  | nil => simp [renderSafe]
  | cons x xs ih =>
    rw [renderSafe,ih,List.length_cons,Nat.succ_mul xs.length]
    cases h : safe x <;> simp [h] <;> omega

def fast (n : Nat) :=
  let r := enumerate (columns n)
  let z := renderSafe n r.1
  (z.1,r.2+z.2+6*n+2)
theorem verified (n : Nat) :
    (fast n).1.Nodup ∧
    (∀ b, b ∈ (fast n).1 ↔ ∃ s, Solution n s ∧ b = draw n s) ∧
    (fast n).2 ≤ (22*n+1)*fact n + fact n*(60*((n+1)*(n+1))) + 7*n+4 := by
  have hd : (columns n).Nodup := by simp [columns,List.Nodup,List.pairwise_map];exact List.pairwise_lt_range.imp (by intros;omega)
  obtain ⟨nd,m,c⟩ := complete _ hd
  have l : (columns n).length = n := by simp [columns]
  have g : (enumerate (columns n)).1.length = fact n := by
    simp only [enumerate,l]; exact gen_size n _ l
  rw [l] at c
  simp only [fast,rendering,g]
  refine ⟨?_,?_,by omega⟩
  · rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (nd.filter safe)
    intro a b ha _ ne e
    exact ne (draw_inj n a b (fun _ hv => ((m a).mp (List.mem_filter.mp ha).1).mem_iff.mp hv) e)
  · intro b; simp [Solution,safe,m,and_assoc];grind
#guard (fast 4).1.length == 2
end Hot100.P51
