import CodewithProve.Hot100.Queens
namespace Hot100.Explore

structure Search (σ α : Type) where
  done : σ → Bool
  choices : σ → List α
  next : σ → α → σ
  charge : σ → Nat

variable {σ α : Type} (s : Search σ α)
def tree (u : σ) : Nat → List (List α)
  | 0 => if s.done u then [[]] else []
  | n+1 => if s.done u then [[]] else
    (s.choices u).flatMap fun x => (tree (s.next u x) n).map (x::·)

def accepts (u : σ) : List α → Prop
  | [] => s.done u = true
  | x::xs => s.done u = false ∧ x ∈ s.choices u ∧ accepts (s.next u x) xs

theorem members (u : σ) (n : Nat) (xs : List α) :
    xs ∈ tree s u n ↔ xs.length ≤ n ∧ accepts s u xs := by
  induction n generalizing u xs with
  | zero => cases xs <;> cases h : s.done u <;> simp [tree,h,accepts]
  | succ n ih =>
    cases xs <;> cases h : s.done u <;> simp [tree,h,accepts,ih] <;> grind

theorem unique (u : σ) (n : Nat) (h : ∀ v, (s.choices v).Nodup) :
    (tree s u n).Nodup := by
  induction n generalizing u with
  | zero => rw [tree];split <;> simp
  | succ n ih =>
    rw [tree];split
    · simp
    rw [List.Nodup,List.pairwise_flatMap]
    constructor
    · intro x _; simpa [List.Nodup,List.pairwise_map] using ih (s.next u x)
    · apply (h u).imp
      intro x y ne a ha b hb e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      exact ne (List.cons.inj e).1

-- Ghost cost of the same tree. At a node charge its own tests,
-- transitions and branch construction. Each emitted suffix pays for
-- mapping a cons and concatenation in its parent.
def work (u : σ) : Nat → Nat
  | 0 => s.charge u
  | n+1 => if s.done u then s.charge u else
    s.charge u + ((s.choices u).map fun x =>
      work (s.next u x) n + 8*(tree s (s.next u x) n).length).sum

theorem total {b : Nat} (l : List α) (f : α → Nat) (v : Nat) (hl : l.length ≤ b)
    (h : ∀ x, f x ≤ v) : (l.map f).sum ≤ v*b := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left v hl)
  clear hl
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ];have := h x;omega

theorem bound (u : σ) (n b c : Nat) (hb : 2 ≤ b)
    (hc : ∀ u, s.charge u ≤ c) (fan : ∀ u, (s.choices u).length ≤ b) :
    (tree s u n).length ≤ b^n ∧ work s u n + c ≤ (2*c+8*n)*b^n := by
  induction n generalizing u with
  | zero => have := hc u; rw [tree,work];split <;> simp <;> omega
  | succ n ih =>
    have hp : 1 ≤ b^n := Nat.pow_pos (by omega)
    rw [tree,work]
    split
    · have h := hc u
      have z : 1 ≤ b^(n+1) := Nat.pow_pos (by omega)
      have := Nat.mul_le_mul_left (2*c+8*(n+1)) z
      simp only [List.length_cons,List.length_nil];omega
    · constructor
      · rw [List.length_flatMap,Nat.pow_succ]
        exact total _ _ _ (fan u) (fun x => by simp only [List.length_map];exact (ih _).1)
      · let v := (2*c+8*n)*b^n + 8*b^n - c
        have upper (x : α) : work s (s.next u x) n + 8*(tree s (s.next u x) n).length ≤ v := by
          obtain ⟨l,w⟩ := ih (s.next u x)
          unfold v; omega
        have t := total _ _ v (fan u) upper
        have z := (ih u).2
        have e : v+c = (2*c+8*(n+1))*b^n := by
          rw [Nat.mul_succ 8,← Nat.add_assoc,Nat.add_mul (2*c+8*n)]
          unfold v;omega
        rw [Nat.pow_succ,← Nat.mul_assoc,← e,Nat.add_mul]
        have := Nat.mul_le_mul_left c hb
        have := hc u
        omega
end Hot100.Explore
