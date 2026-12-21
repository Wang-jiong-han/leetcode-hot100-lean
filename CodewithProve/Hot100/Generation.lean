import CodewithProve.Hot100.NumericBounds
namespace Hot100

theorem uniformFlatten {f : α → List β} {k : Nat} (xs : List α)
    (h : ∀ x ∈ xs, (f x).length = k) : (xs.flatMap f).length = xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,h _ (by simp),ih (fun y hy => h y (by simp [hy]))]
    simp [Nat.add_mul,Nat.add_comm]

theorem cell_count {α : Type} (xs : List (List α)) (k : Nat) (h : ∀ a ∈ xs, a.length = k) :
    xs.flatten.length = xs.length*k := by
  simpa using uniformFlatten (f := id) (k := k) xs h

namespace P46
def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

-- Each nonempty frame picks the next element and removes it. The
-- recursion counter is fixed to the input length in enumerate.
def gen : Nat → List Int → List (List Int)
  | 0,_ => [[]]
  | n+1,xs => xs.flatMap fun x => (gen n (xs.erase x)).map (x::·)

theorem gen_size (n : Nat) (xs : List Int) (h : xs.length = n) :
    (gen n xs).length = fact n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [gen,uniformFlatten (k := fact n),h,fact]
    intro x hx
    rw [List.length_map,ih _ (by rw [List.length_erase_of_mem hx,h]; simp)]

theorem gen_correct (n : Nat) (xs : List Int) (h : xs.length = n) (d : xs.Nodup) :
    (gen n xs).Nodup ∧ ∀ ys, ys ∈ gen n xs ↔ ys.Perm xs := by
  induction n generalizing xs with
  | zero =>
    simp at h
    simp [h,gen]
  | succ n ih =>
    have recOK (x : Int) (hx : x ∈ xs) := ih (xs.erase x)
      (by rw [List.length_erase_of_mem hx,h]; simp) (d.erase x)
    rw [gen]
    constructor
    · rw [List.Nodup,List.pairwise_flatMap]
      constructor
      · intro x hx; simpa [List.Nodup,List.pairwise_map] using (recOK _ hx).1
      · apply d.imp
        intro x y ne a ha b hb e
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
        exact ne (List.cons.inj e).1
    · intro ys
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨x,hx,e⟩
        obtain ⟨zs,hz,rfl⟩ := List.mem_map.mp e
        exact (List.Perm.cons x (((recOK _ hx).2 zs).mp hz)).trans
          (List.perm_cons_erase hx).symm
      · intro hp
        cases ys with
        | nil => have := hp.length_eq; simp [h] at this
        | cons a ys =>
          have ha : a ∈ xs := hp.mem_iff.mp (by simp)
          refine ⟨a,ha,List.mem_map.mpr ⟨ys,((recOK _ ha).2 ys).mpr ?_,rfl⟩⟩
          exact List.Perm.cons_inv (hp.trans (List.perm_cons_erase ha))

-- Word costs for the generator. For each branch, scan/copy up to n+1
-- cells for erase, call the child, and map/append its list of answers.
-- Finally materialize independent result rows, charging a cell per entry.
def treeWork : Nat → List Int → Nat
  | 0,_ => 1
  | n+1,xs => 1 + (xs.map fun x =>
      let rest := xs.erase x
      6*(n+1)+treeWork n rest+5*(gen n rest).length).sum

def enumerate (xs : List Int) :=
  let ys := gen xs.length xs
  (ys,treeWork xs.length xs + 2*ys.flatten.length + xs.length)

theorem fact_pos (n : Nat) : n+1 ≤ 2*fact n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [fact,Nat.mul_left_comm]
    have := Nat.mul_le_mul_left (n+1) (show 2 ≤ 2*fact n by omega)
    omega

theorem sumBound (xs : List α) (f : α → Nat) (k : Nat) (h : ∀ x ∈ xs, f x ≤ k) :
    (xs.map f).sum ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem workBound (n : Nat) (xs : List Int) (h : xs.length = n) :
    treeWork n xs ≤ (20*n+1)*fact n := by
  induction n generalizing xs with
  | zero => simp [treeWork,fact]
  | succ n ih =>
    rw [treeWork,fact]
    apply Nat.le_trans (Nat.add_le_add_left
      (sumBound xs _ ((20*n+1)*fact n + 17*fact n) ?_) 1)
    · rw [h,Nat.mul_left_comm (20*(n+1)+1)]
      have hp : 1 ≤ fact n := by have := fact_pos n; omega
      have e : (20*n+1)*fact n + 17*fact n + 1 ≤ (20*(n+1)+1)*fact n := by
        simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
        omega
      have hh := Nat.mul_le_mul_left (n+1) e
      rw [Nat.mul_add (n+1) _ 1,Nat.mul_one] at hh
      omega
    · intro x hx
      have he : (xs.erase x).length = n := by rw [List.length_erase_of_mem hx,h]; simp
      simp only [gen_size _ _ he]
      have := ih _ he
      have := fact_pos n
      omega

theorem complete (xs : List Int) (h : xs.Nodup) :
    (enumerate xs).1.Nodup ∧ (∀ ys, ys ∈ (enumerate xs).1 ↔ ys.Perm xs) ∧
    (enumerate xs).2 ≤ (22*xs.length+1)*fact xs.length + xs.length := by
  obtain ⟨hd,hm⟩ := gen_correct _ _ rfl h
  refine ⟨hd,hm,?_⟩
  simp only [enumerate]
  rw [cell_count _ xs.length (fun a ha => ((hm a).mp ha).length_eq),gen_size _ _ rfl]
  have := workBound _ xs rfl
  rw [Nat.add_mul,Nat.mul_assoc] at this
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (fact xs.length) xs.length]
  omega

end P46
open P46 in
theorem P46.lower (xs : List Int) (h : xs.Nodup) (out : List (List Int)) (w : Nat)
    (ok : ∀ ys, ys ∈ out ↔ ys.Perm xs) (writes : out.flatten.length ≤ w) :
    fact xs.length * xs.length ≤ w := by
  obtain ⟨hd,hm⟩ := gen_correct _ _ rfl h
  have sub : gen xs.length xs ⊆ out := fun y hy => (ok y).mpr ((hm y).mp hy)
  have hl := hd.length_le_of_subset sub
  rw [gen_size _ _ rfl] at hl
  rw [cell_count _ xs.length (fun y hy => ((ok y).mp hy).length_eq)] at writes
  exact Nat.le_trans (Nat.mul_le_mul_right _ hl) writes

namespace P46
#guard (enumerate [1,2,3,4]).1.length == 24
end P46

-- All subsets in flat form have n*2^(n-1) element cells.
theorem subset_cells (xs : List Int) :
    2*(subsets xs).flatten.length = xs.length * 2^xs.length := by
  have addOne (x : Int) (l : List (List Int)) :
      (l.map (x::·)).flatten.length = l.flatten.length + l.length := by
    induction l <;> simp_all [List.length_flatten] <;> omega
  induction xs with
  | nil => simp [subsets]
  | cons x xs ih =>
    rw [subsets,List.flatten_append,List.length_append,addOne,length_subsets,List.length_cons,
      Nat.pow_succ,Nat.add_mul,Nat.one_mul,← Nat.mul_assoc]
    omega

theorem P78.flat_lower (xs : List Int) (out : List (List Int)) (w : Nat)
    (ok : out.Perm (subsets xs)) (writes : out.flatten.length ≤ w) :
    xs.length*2^xs.length ≤ 2*w := by
  rw [← subset_cells,← ok.flatten.length_eq]
  omega
end Hot100
