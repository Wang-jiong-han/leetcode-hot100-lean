import CodewithProve.Hot100.Packing
namespace Hot100
namespace P17
abbrev Word := List Char
def Spells : List Nat → Word → Prop
  | [],[] => True
  | d::ds,c::cs => c ∈ letters d ∧ Spells ds cs
  | _,_ => False

theorem alphabet (d : Nat) (h : 2 ≤ d ∧ d ≤ 9) :
    (letters d).Nodup ∧ (letters d).length ≤ 4 := by
  have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def expandDigits : List Nat → List Word × Nat
  | [] => ([[]],2)
  | d::ds =>
    let r := expandDigits ds
    ((letters d).flatMap (fun c => r.1.map (c::·)),r.2+40*r.1.length+20)

theorem expanded (ds : List Nat) (ok : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ 9) :
    let r := expandDigits ds
    r.1.Nodup ∧ (∀ w, w ∈ r.1 ↔ Spells ds w) ∧
    r.1.length ≤ 4^ds.length ∧ r.2 ≤ 20*4^ds.length := by
  induction ds with
  | nil => exact ⟨by simp [expandDigits],by intro w;cases w <;> simp [expandDigits,Spells],
      by decide,by decide⟩
  | cons d ds ih =>
    obtain ⟨hd,hl⟩ := alphabet d (ok d (by simp))
    obtain ⟨nd,m,l,c⟩ := ih (fun x hx => ok x (by simp [hx]))
    simp only [expandDigits,List.length_cons,Nat.pow_succ]
    refine ⟨?_,?_,?_,by have := Nat.pow_pos (by decide : 0 < 4) (n:=ds.length);omega⟩
    · rw [List.Nodup,List.pairwise_flatMap]
      constructor
      · intro x _;simpa [List.Nodup,List.pairwise_map] using nd
      · apply hd.imp
        intro x y ne u hu v hv e
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
        exact ne (List.cons.inj e).1
    · intro w
      cases w <;> simp [Spells,m]
    · rw [uniformFlatten _ (k := (expandDigits ds).1.length) (by simp),Nat.mul_comm]
      exact Nat.mul_le_mul l hl
def fast (ds : List Nat) :=
  if ds.isEmpty then ([],2) else
    let r := expandDigits ds
    (r.1.map (fun w => w.map id),r.2+r.1.length*(6*ds.length+4)+3)
theorem verified (ds : List Nat) (ok : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ 9) :
    (fast ds).1.Nodup ∧ (∀ w, w ∈ (fast ds).1 ↔ ds ≠ [] ∧ Spells ds w) ∧
    (fast ds).2 ≤ 4^ds.length*(6*ds.length+24)+3 := by
  obtain ⟨nd,m,l,c⟩ := expanded ds ok
  by_cases h : ds = []
  · simp [h,fast]
  · have le := Nat.mul_le_mul_right (6*ds.length+4) l
    rw [show 6*ds.length+24 = (6*ds.length+4)+20 by omega,Nat.mul_add (4^ds.length)]
    simp [fast,h,nd,m];omega
#guard (fast [2,3]).1.length == 9
end P17
end Hot100
