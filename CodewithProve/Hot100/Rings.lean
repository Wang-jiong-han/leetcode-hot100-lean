import CodewithProve.Hot100.Matrices
namespace Hot100.P54

-- Clockwise order of concentric rings. On a nondegenerate ring each
-- side includes its starting corner and excludes its ending corner.
abbrev Cell := Nat × Nat
def indices (d : Nat) : Nat → Nat → List Cell
  | 0,_ => []
  | _+1,0 => []
  | 1,n+1 => (List.range (n+1)).map (fun j => (d,d+j))
  | m+2,1 => (List.range (m+2)).map (fun i => (d+i,d))
  | m+2,n+2 =>
    (List.range (n+1)).map (fun j => (d,d+j)) ++
    (List.range (m+1)).map (fun i => (d+i,d+n+1)) ++
    (List.range (n+1)).map (fun j => (d+m+1,d+n+1-j)) ++
    (List.range (m+1)).map (fun i => (d+m+1-i,d)) ++ indices (d+1) m n
termination_by m _ => m

def side (f : Nat → Int) (n : Nat) (suffix : List Int × Nat) :=
  let z := fillLine (fun i => (f i,6)) n suffix.1
  (z.1,z.2+suffix.2+3)
theorem edge (f : Nat → Int) (n : Nat) (s : List Int × Nat) :
    (side f n s).1 = (List.range n).map f ++ s.1 ∧ (side f n s).2 ≤ 11*n+s.2+5 := by
  obtain ⟨e,w⟩ := fill_ok (fun i => (f i,6)) n s.1 6 (by simp)
  exact ⟨e,by simp only [side];omega⟩

def rings (a : MatrixAt) (d : Nat) : Nat → Nat → List Int × Nat
  | 0,_ => ([],3)
  | _+1,0 => ([],3)
  | 1,n+1 => side (fun j => a d (d+j)) (n+1) ([],3)
  | m+2,1 => side (fun i => a (d+i) d) (m+2) ([],3)
  | m+2,n+2 =>
    let inner := rings a (d+1) m n
    let l := side (fun i => a (d+m+1-i) d) (m+1) inner
    let b := side (fun j => a (d+m+1) (d+n+1-j)) (n+1) l
    let r := side (fun i => a (d+i) (d+n+1)) (m+1) b
    side (fun j => a d (d+j)) (n+1) r
termination_by m _ => m

theorem traced (a : MatrixAt) (d m n : Nat) :
    (rings a d m n).1 = (indices d m n).map (fun p => a p.1 p.2) ∧
    (rings a d m n).1.length = m*n ∧ (rings a d m n).2 ≤ 16*(m*n)+3 := by
  match m,n with
  | 0,n => simp [rings,indices]
  | m+1,0 => simp [rings,indices]
  | 1,n+1 =>
    obtain ⟨p,w⟩ := edge (fun j => a d (d+j)) (n+1) ([],3)
    simp [rings,indices,p,Function.comp_def] at *;omega
  | m+2,1 =>
    obtain ⟨p,w⟩ := edge (fun i => a (d+i) d) (m+2) ([],3)
    simp [rings,indices,p,Function.comp_def] at *;omega
  | m+2,n+2 =>
    obtain ⟨p,h,w⟩ := traced a (d+1) m n
    let l := side (fun i => a (d+m+1-i) d) (m+1) (rings a (d+1) m n)
    let b := side (fun j => a (d+m+1) (d+n+1-j)) (n+1) l
    let r := side (fun i => a (d+i) (d+n+1)) (m+1) b
    obtain ⟨el,wl⟩ := edge (fun i => a (d+m+1-i) d) (m+1) (rings a (d+1) m n)
    obtain ⟨eb,wb⟩ := edge (fun j => a (d+m+1) (d+n+1-j)) (n+1) l
    obtain ⟨er,wr⟩ := edge (fun i => a (d+i) (d+n+1)) (m+1) b
    obtain ⟨et,wt⟩ := edge (fun j => a d (d+j)) (n+1) r
    unfold r b l at et wt
    unfold b l at er wr
    unfold l at eb wb
    rw [rings,indices]
    simp only [et,er,eb,el,List.length_append,List.length_map,List.length_range,p,
      List.map_append,List.map_map,Function.comp_def,List.append_assoc,Nat.add_mul,Nat.mul_add] at ⊢
    rw [p,List.length_map] at h
    exact ⟨trivial,by omega,by omega⟩
termination_by m

def fast (a : MatrixAt) (m n : Nat) := rings a 0 m n
theorem verified (a : MatrixAt) (m n : Nat) :
    (fast a m n).1 = (indices 0 m n).map (fun p => a p.1 p.2) ∧
    (fast a m n).1.length = m*n ∧ (fast a m n).2 ≤ 16*(m*n)+3 := traced .. 
#guard (fast (fun i j => (3*i+j+1 : Nat)) 3 3).1 == [1,2,3,6,9,8,7,4,5]
end Hot100.P54
