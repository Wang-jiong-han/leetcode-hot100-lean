import CodewithProve.Hot100.Anagrams
namespace Hot100
abbrev MatrixAt := Nat → Nat → Int

-- Reverse countdown, producing the indices 0 through n-1 in order.
def fillLine (f : Nat → α × Nat) (n : Nat) (r : List α) : List α × Nat :=
  match n with
  | 0 => (r,2)
  | n+1 =>
    let z := f n
    let v := fillLine f n (z.1::r)
    (v.1,v.2+z.2+5)
theorem fill_ok (f : Nat → α × Nat) (n : Nat) (r : List α) (w : Nat)
    (h : ∀ i < n, (f i).2 ≤ w) :
    (fillLine f n r).1 = ((List.range n).map (fun i => (f i).1)) ++ r ∧
    (fillLine f n r).2 ≤ n*(w+5)+2 := by
  induction n generalizing r with
  | zero => simp [fillLine]
  | succ n ih =>
    obtain ⟨e,b⟩ := ih ((f n).1::r) (fun i hi => h i (by omega))
    have := h n (by omega)
    simp only [fillLine,e,List.range_succ,List.map_append,List.append_assoc,List.map_cons,
      List.map_nil,List.singleton_append,Nat.succ_mul]
    exact ⟨trivial,by omega⟩

def render (a : MatrixAt) (m n : Nat) (w : Nat) :=
  fillLine (fun i => fillLine (fun j => (a i j,w)) n []) m []
def ImageOf (a : MatrixAt) (m n : Nat) (s : List (List Int)) :=
  s.length = m ∧ ∀ i < m, ∃ row, s[i]? = some row ∧ row.length = n ∧
    ∀ j < n, row[j]? = some (a i j)

theorem rendered (a : MatrixAt) (m n w : Nat) :
    ImageOf a m n (render a m n w).1 ∧ (render a m n w).2 ≤ m*(n*(w+5)+7)+2 := by
  have hr (i : Nat) := fill_ok (fun j => (a i j,w)) n [] w (by simp)
  obtain ⟨e,b⟩ := fill_ok (fun i => fillLine (fun j => (a i j,w)) n []) m [] (n*(w+5)+2)
    (fun i _ => (hr i).2)
  unfold render
  rw [e,List.append_nil]
  refine ⟨⟨by simp,fun i hi => ?_⟩,b⟩
  rw [List.getElem?_map,List.getElem?_range hi,Option.map_some,(hr i).1,List.append_nil]
  exact ⟨_,rfl,by simp,by intro j hj;rw [List.getElem?_map,List.getElem?_range hj];rfl⟩

def P48.fast (a : MatrixAt) (n : Nat) := render (fun i j => a (n-1-j) i) n n 5
theorem P48.verified (a : MatrixAt) (n : Nat) :
    ImageOf (fun i j => a (n-1-j) i) n n (P48.fast a n).1 ∧
    (P48.fast a n).2 ≤ n*(n*10+7)+2 := rendered .. 

namespace P73
def flag (a : Nat → Int) : Nat → Bool × Nat
  | 0 => (false,2)
  | n+1 => if a n = 0 then (true,5) else
    let r := flag a n
    (r.1,r.2+5)
theorem flag_ok (a : Nat → Int) (n : Nat) :
    ((flag a n).1 = true ↔ ∃ i < n, a i = 0) ∧ (flag a n).2 ≤ 5*n+2 := by
  induction n with
  | zero => simp [flag]
  | succ n ih =>
    rw [flag]
    split
    · exact ⟨⟨fun _ => ⟨n,by omega,by assumption⟩,fun _ => rfl⟩,by simp;omega⟩
    · simp only [ih.1]
      exact ⟨by grind,by omega⟩

def marks (a : MatrixAt) (m n : Nat) :=
  let z := fillLine (fun i => flag (a i) n) m []
  (z.1.toArray,z.2+4*m+2)
theorem marked (a : MatrixAt) (m n : Nat) :
    (∀ i < m, (marks a m n).1[i]?.getD false = true ↔ ∃ j < n, a i j = 0) ∧
    (marks a m n).2 ≤ m*(5*n+7)+4*m+4 := by
  obtain ⟨e,b⟩ := fill_ok (fun i => flag (a i) n) m [] (5*n+2)
    (fun i _ => (flag_ok _ _).2)
  rw [show 5*n+2+5 = 5*n+7 by omega] at b
  simp only [marks,e,List.append_nil]
  refine ⟨?_,by omega⟩
  intro i hi
  simpa [List.getElem?_range hi] using (flag_ok (a i) n).1

def fast (a : MatrixAt) (m n : Nat) :=
  let r := marks a m n
  let c := marks (fun j i => a i j) n m
  let z := render (fun i j =>
    if r.1[i]?.getD false || c.1[j]?.getD false then 0 else a i j) m n 9
  (z.1,r.2+c.2+z.2)
open Classical in
theorem verified (a : MatrixAt) (m n : Nat) :
    ImageOf (fun i j => if (∃ k < n, a i k = 0) ∨ (∃ k < m, a k j = 0) then 0 else a i j)
      m n (fast a m n).1 ∧ (fast a m n).2 ≤ 24*(m*n)+18*m+11*n+10 := by
  obtain ⟨rows,wr⟩ := marked a m n
  obtain ⟨cols,wc⟩ := marked (fun j i => a i j) n m
  obtain ⟨⟨l,h⟩,w⟩ := rendered (fun i j =>
    if (marks a m n).1[i]?.getD false || (marks (fun j i => a i j) n m).1[j]?.getD false
    then 0 else a i j) m n 9
  unfold fast
  refine ⟨⟨l,?_⟩,?_⟩
  · intro i hi
    obtain ⟨r,u,v,p⟩ := h i hi
    refine ⟨r,u,v,?_⟩
    intro j hj
    simpa only [Bool.or_eq_true,rows i hi,cols j hj] using p j hj
  · simp only [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm n 5,Nat.mul_comm m 5,
      Nat.mul_comm n 14,Nat.mul_comm m 14] at wr wc w
    simp only [Nat.mul_assoc,Nat.mul_comm n m] at wr wc w
    simp only
    omega
#guard (fast (fun i j => if i+j = 0 then 0 else 1) 2 2).1 == [[0,0],[0,1]]
end P73
end Hot100
