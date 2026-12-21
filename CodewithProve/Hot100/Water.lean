import CodewithProve.Hot100.Rings
namespace Hot100.P42
-- Left maximum goes down the stack. Right maximum and accumulated
-- trapped water come back up in the same pass.
def fill (p : Nat) : List Nat → Nat × Nat × Nat
  | [] => (0,0,3)
  | x::xs =>
    let l := max p x
    let r := fill l xs
    let high := max x r.2.1
    (min l high - x + r.1,high,r.2.2+12)

def depth (p : Nat) (a : List Nat) (i : Nat) :=
  min ((a.take (i+1)).foldl max p) (peak (a.drop i)) - a.getD i 0

theorem high_cons (x : Nat) (a : List Nat) : peak (x::a) = max x (peak a) := by
  simp only [peak,List.foldl_cons,Nat.zero_max,List.foldl_max]
  cases a.max? <;> simp

theorem filled (a : List Nat) (p : Nat) :
    fill p a = (((List.range a.length).map (depth p a)).sum,peak a,12*a.length+3) := by
  induction a generalizing p with
  | nil => rfl
  | cons x xs ih =>
    have shift : depth p (x::xs) ∘ Nat.succ = depth (max p x) xs := by
      funext i; simp [depth,List.getD_eq_getElem?_getD]
    rw [fill,ih,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,shift,
      List.sum_cons,high_cons]
    have e : depth p (x::xs) 0 = min (max p x) (max x (peak xs))-x := by
      simp [depth,high_cons,List.getD_eq_getElem?_getD]
    rw [e]
    congr 2

def fast (a : List Nat) := fill 0 a
theorem verified (a : List Nat) :
    (fast a).1 = ((List.range a.length).map (value a)).sum ∧
    (fast a).2.2 = 12*a.length+3 := by
  rw [fast,filled];exact ⟨rfl,rfl⟩
#guard (fast [0,1,0,2,1,0,1,3,2,1,2,1]).1 == 6
end Hot100.P42
