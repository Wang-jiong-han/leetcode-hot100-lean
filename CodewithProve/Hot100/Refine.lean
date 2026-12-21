import CodewithProve.Hot100.Fast

namespace Hot100

-- Operational composition: add the actual transition cost, including
-- work depending on the accumulator. Construction of xs is separate.
def measured (f : α → β → β) (w : α → β → Nat) (z : β) : List α → β × Nat
  | [] => (z,0)
  | a::as => let r := measured f w z as; (f a r.1, w a r.1 + r.2)

theorem measured_bound (f : α → β → β) (w : α → β → Nat) (z : β) (xs : List α)
    (B : Nat) (hw : ∀ a ∈ xs, ∀ r, w a r ≤ B) :
    (measured f w z xs).1 = (scan f z xs).1 ∧ (measured f w z xs).2 ≤ xs.length * B := by
  induction xs with
  | nil => simp [measured,scan]
  | cons x xs ih =>
    obtain ⟨h1,h2⟩ := ih (fun a ha => hw a (by simp [ha]))
    simp only [measured,scan,List.length_cons,Nat.add_mul,Nat.one_mul]
    constructor
    · rw [h1]
    · rw [Nat.add_comm (xs.length*B)]
      exact Nat.add_le_add (hw _ (by simp) _) h2

theorem best_some {xs : List α} {p : α → Bool} {f : α → Int} {r : Option α}
    (h : Best xs p f r) {x : α} (hx : x ∈ xs) (hp : p x = true) :
    ∃ y, r = some y ∧ y ∈ xs ∧ p y = true ∧ ∀ z ∈ xs, p z = true → f z ≤ f y := by
  cases r with
  | none => exact False.elim (h x hx hp)
  | some y => exact ⟨y,rfl,h⟩

theorem P1.solution (a : List Int) (t : Int) (i j : Nat) (lt : i < j) (hj : j < a.length)
    (eq : a.getD i 0 + a.getD j 0 = t) :
    ∃ u v, (P1.run a t).1 = some (u,v) ∧ u < v ∧ v < a.length ∧
      a.getD u 0 + a.getD v 0 = t := by
  obtain ⟨⟨u,v⟩,e,m,p,_⟩ := best_some (P1.correct a t) (x := (i,j))
    ((mem_pairs ..).mpr ⟨by omega,hj⟩) (by exact decide_eq_true ⟨lt,eq⟩)
  simp only [P1.valid,decide_eq_true_eq] at p
  exact ⟨u,v,e,p.1,((mem_pairs ..).mp m).2,p.2⟩

theorem P11.maximum (a : List Nat) (h : 2 ≤ a.length) :
    ∃ u v, (P11.run a).1 = some (u,v) ∧ u < v ∧ v < a.length ∧
      ∀ i j, i < j → j < a.length →
        (j-i)*min (a.getD i 0) (a.getD j 0) ≤ (v-u)*min (a.getD u 0) (a.getD v 0) := by
  obtain ⟨⟨u,v⟩,e,m,p,hi⟩ := best_some (P11.correct a) (x := (0,1))
    ((mem_pairs ..).mpr ⟨by omega,by omega⟩) (by simp [P11.valid])
  refine ⟨u,v,e,by simpa [P11.valid] using p,((mem_pairs ..).mp m).2,?_⟩
  intro i j lt hj
  exact Int.ofNat_le.mp (hi (i,j) ((mem_pairs ..).mpr ⟨by omega,hj⟩)
    (by simp [P11.valid,lt]))

theorem subsets_nodup (xs : List α) (h : xs.Nodup) : (subsets xs).Nodup := by
  induction xs with
  | nil => simp [subsets]
  | cons x xs ih =>
    obtain ⟨hn,hr⟩ := List.nodup_cons.mp h
    have hrec := ih hr
    rw [subsets,List.nodup_append]
    refine ⟨hrec,?_,?_⟩
    · simpa [List.Nodup,List.pairwise_map] using hrec
    · intro a ha b hb e
      obtain ⟨ys,_,rfl⟩ := List.mem_map.mp hb
      subst a
      exact hn (((mem_subsets ..).mp ha).subset (by simp))

theorem P78.enumerates (xs : List Int) (h : xs.Nodup) :
    (P78.run xs).1.Nodup ∧ ∀ y, y ∈ (P78.run xs).1 ↔ y.Sublist xs := by
  rw [P78.correct]
  constructor
  · exact (subsets_nodup xs h).filter _
  · simp [P78.domain,P78.valid,mem_subsets]

theorem P78.universal (xs : List Int) (h : xs.Nodup) (out : List (List Int))
    (complete : ∀ y, y.Sublist xs → y ∈ out) (w : Nat) (writes : out.length ≤ w) :
    2^xs.length ≤ w := by
  have sub : subsets xs ⊆ out := fun y e => complete y ((mem_subsets ..).mp e)
  simpa using Nat.le_trans ((subsets_nodup xs h).length_le_of_subset sub) writes

theorem P300.longest (a : List Int) :
    ∃ y, (P300.run a).1 = some y ∧ y.Sublist a ∧ y.Pairwise (· < ·) ∧
      ∀ z : List Int, z.Sublist a → z.Pairwise (· < ·) → z.length ≤ y.length := by
  obtain ⟨y,e,m,p,hi⟩ := best_some (P300.correct a) (x := [])
    ((mem_subsets ..).mpr (by simp)) (by simp [P300.valid])
  refine ⟨y,e,(mem_subsets ..).mp m,by simpa [P300.valid] using p,?_⟩
  intro z hz hp
  exact Int.ofNat_le.mp (hi z ((mem_subsets ..).mpr hz) (by simp [P300.valid,hp]))

theorem P1143.longest (a b : List Char) :
    ∃ y, (P1143.run a b).1 = some y ∧ y.Sublist a ∧ y.Sublist b ∧
      ∀ z : List Char, z.Sublist a → z.Sublist b → z.length ≤ y.length := by
  obtain ⟨y,e,m,p,hi⟩ := best_some (P1143.correct a b) (x := [])
    ((mem_subsets ..).mpr (by simp)) (by simp [P1143.valid])
  refine ⟨y,e,(mem_subsets ..).mp m,by simpa [P1143.valid] using p,?_⟩
  intro z hz hp
  exact Int.ofNat_le.mp (hi z ((mem_subsets ..).mpr hz) (by simp [P1143.valid,hp]))

theorem P416.partition (a : List Nat) :
    (P416.run a).1 = true ↔ ∃ y : List Nat, y.Sublist a ∧ 2*y.sum = a.sum := by
  simp [P416.correct,P416.domain,P416.valid,mem_subsets]

theorem P74.membership (a : List (List Int)) (t : Int) :
    (P74.run a t).1 = true ↔ ∃ row ∈ a, t ∈ row := by
  simp [P74.correct,P74.domain,P74.valid,List.mem_flatten]

theorem P240.membership (a : List (List Int)) (t : Int) :
    (P240.run a t).1 = true ↔ ∃ row ∈ a, t ∈ row := by
  simp [P240.correct,P240.domain,P240.valid]

theorem P118.cells (n : Nat) : 2*(P118.run n).1.flatten.length = n*(n+1) := by
  rw [P118.correct]
  exact triangle_size _

end Hot100
