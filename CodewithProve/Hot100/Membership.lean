import CodewithProve.Hot100.Identity
namespace Hot100

def indexSet {α : Type} [BEq α] [Hashable α] : List α → Std.HashSet α × Nat
  | [] => (∅,2)
  | x::xs =>
    let v := indexSet xs
    (v.1.insert x,v.2+4)
theorem index_ok {α : Type} [BEq α] [Hashable α] [LawfulBEq α] (a : List α) :
    (∀ x, x ∈ (indexSet a).1 ↔ x ∈ a) ∧ (indexSet a).2 = 4*a.length+2 := by
  induction a with
  | nil => simp [indexSet]
  | cons x xs ih =>
    simp [indexSet,Std.HashSet.mem_insert,ih.1,ih.2]
    grind

namespace P160
def findCommon (s : Std.HashSet Nat) : List Nat → Option Nat × Nat
  | [] => (none,2)
  | x::xs => if x ∈ s then (some x,5) else
      let z := findCommon s xs
      (z.1,z.2+5)
def First (a b : List Nat) : Option Nat → Prop
  | none => ∀ x ∈ a, x ∉ b
  | some x => x ∈ b ∧ ∃ l r, a = l ++ x::r ∧ ∀ y ∈ l, y ∉ b
def fast (a b : List Nat) :=
  let s := indexSet b
  let z := findCommon s.1 a
  (z.1,s.2+z.2)
theorem verified (a b : List Nat) :
    First a b (fast a b).1 ∧ (fast a b).2 ≤ 5*a.length+4*b.length+4 := by
  obtain ⟨e,w⟩ := index_ok b
  simp only [fast,w]
  induction a with
  | nil => simp [findCommon,First]
  | cons x xs ih =>
    rw [findCommon]
    split
    · rename_i h
      exact ⟨⟨(e x).mp h,[],xs,rfl,by simp⟩,by simp;omega⟩
    · rename_i h
      have hx := mt (e x).mpr h
      obtain ⟨p,u⟩ := ih
      refine ⟨?_,by simp only [List.length_cons];omega⟩
      cases g : (findCommon (indexSet b).1 xs).1 with
      | none => simp [g,First,hx] at p ⊢;exact p
      | some v =>
        rw [g] at p
        obtain ⟨pv,l,r,t,hl⟩ := p
        exact ⟨pv,x::l,r,by simp [t],by simp [hx];exact hl⟩
#guard (fast [1,2,8,9] [3,8,9]).1 == some 8
end P160

namespace P41
def gapFrom (s : Std.HashSet Int) (i : Nat) : Nat → Nat × Nat
  | 0 => (i,2)
  | f+1 =>
    if (i:Int) ∈ s then
      let r := gapFrom s (i+1) f
      (r.1,r.2+6)
    else (i,5)

theorem upto (s : Std.HashSet Int) (i f : Nat) :
    let r := gapFrom s i f
    i ≤ r.1 ∧ r.1 ≤ i+f ∧ (∀ j, i ≤ j → j < r.1 → (j:Int) ∈ s) ∧
    (r.1 < i+f → (r.1:Int) ∉ s) ∧ r.2 ≤ 6*f+2 := by
  induction f generalizing i with
  | zero => simp [gapFrom];omega
  | succ f ih =>
    rw [gapFrom]
    split
    · rename_i h
      obtain ⟨l,u,b,p,w⟩ := ih (i+1)
      simp only
      refine ⟨by omega,by omega,?_,fun h => p (by omega),by omega⟩
      intro j hj hi
      by_cases e : i = j
      · subst i;exact h
      · exact b j (by omega) hi
    · simp;grind
def fast (a : List Int) :=
  let s := indexSet a
  let z := gapFrom s.1 1 (a.length+1)
  (z.1,s.2+z.2+3*a.length+2)
theorem verified (a : List Int) :
    1 ≤ (fast a).1 ∧ ((fast a).1:Int) ∉ a ∧
    (∀ j : Nat, 1 ≤ j → j < (fast a).1 → (j:Int) ∈ a) ∧
    (fast a).2 ≤ 13*a.length+12 := by
  obtain ⟨e,w⟩ := index_ok a
  obtain ⟨l,_,b,p,u⟩ := upto (indexSet a).1 1 (a.length+1)
  simp only [fast,w]
  refine ⟨l,?_,fun j hj hi => (e _).mp (b j hj hi),by omega⟩
  rw [← e]
  apply p
  apply Classical.byContradiction
  intro h
  let r := (List.range (a.length+1)).map (fun i : Nat => (i:Int)+1)
  have nd : r.Nodup := by
    unfold r
    rw [List.Nodup,List.pairwise_map]
    exact List.pairwise_lt_range.imp (by intros;omega)
  have sub : r ⊆ a := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hi
    simpa using (e _).mp (b (i+1) (by omega) (by omega))
  have := nd.length_le_of_subset sub
  simp [r] at this;omega
#guard (fast [3,4,-1,1]).1 == 2
end P41
end Hot100
