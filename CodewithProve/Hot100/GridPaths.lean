import CodewithProve.Hot100.Table
namespace Hot100
open DP

namespace P62
def routes (i j : Nat) := (words [true,false] (i+j)).filter (fun x => x.count true == i)
def total (i j : Nat) := (routes i j).length
theorem split (i j : Nat) : total (i+1) (j+1) = total i (j+1) + total (i+1) j := by
  unfold total routes
  rw [Nat.add_assoc,← Nat.add_assoc i 1 (j+1),Nat.add_assoc i 1 (j+1),
    show 1+(j+1) = j+1+1 by omega,← Nat.add_assoc,words,
    show i+1+j = i+(j+1) by omega]
  simp [List.filter_map,Function.comp_def]

theorem edges (i : Nat) : total 0 i = 1 ∧ total i 0 = 1 := by
  induction i with
  | zero => decide
  | succ i ih =>
    simp only [total,routes,Nat.zero_add,Nat.add_zero] at ih ⊢
    have no : (words [true,false] i).filter (fun x => x.count true == i+1) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      have h := ((mem_words ..).mp hx).1
      have b := List.count_le_length (a := true) (l := x)
      simp;omega
    rw [words]
    simp [List.filter_map,Function.comp_def,no,ih.1,ih.2]

def rule : Rule := fun i j u l _ => if i = 0 ∨ j = 0 then 1 else u+l
theorem law : Law rule total := by
  constructor
  · exact (edges 0).1.symm
  · exact fun j => (edges (j+1)).1.symm
  · exact fun i => (edges (i+1)).2.symm
  · intro i j; exact (split i j).symm

def fast (i j : Nat) := DP.solve rule i j
theorem verified (i j : Nat) :
    (fast i j).1 = (run (i+1) (j+1)).1 ∧ (routes i j).Nodup ∧
    (∀ p, p ∈ routes i j ↔ p.length = i+j ∧ p.count true = i) ∧
    (fast i j).2 = (i+1)*(20*j+16)-2 := by
  rw [fast,table rule total law,correct]
  refine ⟨?_,(words_unique [true,false] (by decide) _).filter _,?_,rfl⟩
  · unfold valid; simp [total,routes,domain,show i+1+(j+1)-2 = i+j by omega]
  · intro p
    simp [routes,mem_words]
#guard (fast 2 6).1 == 28
end P62

namespace P64
abbrev Grid := Nat → Nat → Nat
-- Coordinates are distances from the destination. The top-left
-- corner of an m+1 by n+1 matrix is (m,n).
inductive Path (a : Grid) : Nat → Nat → Nat → Prop
  | done : Path a 0 0 (a 0 0)
  | down {i j v} : Path a i j v → Path a (i+1) j (a (i+1) j + v)
  | right {i j v} : Path a i j v → Path a i (j+1) (a i (j+1) + v)

def rule (a : Grid) : Rule
  | 0,0,_,_,_ => a 0 0
  | 0,j+1,_,l,_ => a 0 (j+1)+l
  | i+1,0,u,_,_ => a (i+1) 0+u
  | i+1,j+1,u,l,_ => a (i+1) (j+1)+min u l

def best (a : Grid) : Nat → Nat → Nat
  | 0,0 => a 0 0
  | 0,j+1 => a 0 (j+1) + best a 0 j
  | i+1,0 => a (i+1) 0 + best a i 0
  | i+1,j+1 => a (i+1) (j+1) + min (best a i (j+1)) (best a (i+1) j)
termination_by i j => i+j

theorem law (a : Grid) : Law (rule a) (best a) := by
  constructor <;> intros <;> rw [best] <;> rfl

theorem possible (a : Grid) (i j : Nat) : Path a i j (best a i j) := by
  rw [best.eq_def]
  split
  · exact .done
  · exact .right (possible ..)
  · exact .down (possible ..)
  · rename_i i j
    by_cases h : best a i (j+1) ≤ best a (i+1) j
    · rw [Nat.min_eq_left h];exact .down (possible ..)
    · rw [Nat.min_eq_right (by omega)];exact .right (possible ..)
termination_by i+j

theorem optimal {a : Grid} {i j v : Nat} (p : Path a i j v) : best a i j ≤ v := by
  induction p with
  | done => simp [best]
  | @down i j v _ ih => cases j <;> rw [best] <;> omega
  | @right i j v _ ih => cases i <;> rw [best] <;> omega

def fast (a : Grid) (m n : Nat) := DP.solve (rule a) m n
theorem verified (a : Grid) (m n : Nat) :
    Path a m n (fast a m n).1 ∧ (∀ v, Path a m n v → (fast a m n).1 ≤ v) ∧
    (fast a m n).2 = (m+1)*(20*n+16)-2 := by
  rw [fast,table _ _ (law a)]
  exact ⟨possible ..,fun _ => optimal,rfl⟩
#guard (fast (fun i j => if i = j then 1 else 3) 1 1).1 == 5
end P64
end Hot100
