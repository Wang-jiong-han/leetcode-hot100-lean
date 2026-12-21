import CodewithProve.Hot100.Answers

namespace Hot100

theorem words_unique (xs : List α) (h : xs.Nodup) (n : Nat) : (words xs n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.Nodup,List.pairwise_flatMap]
    constructor
    · intro a _
      simpa [List.Nodup,List.pairwise_map] using ih
    · apply h.imp
      intro a b hab y hy z hz e
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
      exact hab (List.cons.inj e).1

theorem P46.permutations (a : List Int) (h : a.Nodup) :
    (run a).1.Nodup ∧ ∀ b, b ∈ (run a).1 ↔ b.Perm a := by
  rw [correct]
  refine ⟨(words_unique a h a.length).filter _,?_⟩
  intro b
  simp only [domain,valid,List.mem_filter,mem_words,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨len,sub⟩,hd⟩
    apply (List.perm_ext_iff_of_nodup hd h).mpr
    intro v
    refine ⟨sub v,?_⟩
    intro hv
    apply Classical.byContradiction
    intro hn
    have hs : v::b ⊆ a := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hv
      · exact sub x hx
    have lt := (List.nodup_cons.mpr ⟨hn,hd⟩).length_le_of_subset hs
    simp [len] at lt; omega
  · intro hp
    exact ⟨⟨hp.length_eq,fun _ => hp.mem_iff.mp⟩,hp.symm.nodup h⟩

theorem P22.enumerates (n : Nat) : (run n).1.Nodup ∧
    ∀ b, b ∈ (run n).1 ↔ b.length = 2*n ∧ balanced b = true := by
  rw [correct]
  refine ⟨(words_unique [true,false] (by decide) (2*n)).filter _,?_⟩
  intro b
  simp [domain,valid,mem_words]

theorem P51.boards (n : Nat) : (run n).1.Nodup ∧ ∀ b, b ∈ (run n).1 ↔
    b.length = n ∧ (∀ j ∈ b, j < n) ∧ b.Nodup ∧
    (b.zipIdx.map fun (v,i) => v+i).Nodup ∧
    (b.zipIdx.map fun (v,i) => (v:Int)-i).Nodup := by
  rw [correct]
  refine ⟨(words_unique _ List.nodup_range _).filter _,?_⟩
  simp [domain,valid,mem_words,and_assoc]

theorem P39.padded (a : List Nat) (t : Nat) (h : (0::a).Nodup) :
    (run a t).1.Nodup ∧ ∀ b, b ∈ (run a t).1 ↔ b.length = t ∧
    (∀ j ∈ b, j = 0 ∨ j ∈ a) ∧ b.sum = t ∧ b.Pairwise (· ≤ ·) := by
  rw [correct]
  refine ⟨(words_unique _ h t).filter _,?_⟩
  simp [domain,valid,mem_words,and_assoc]

theorem P131.splits (s : List Char) : (run s).1.Nodup ∧ ∀ b, b ∈ (run s).1 ↔
    b.Sublist (List.range (s.length-1)) ∧ ∀ t ∈ cuts s b, t = t.reverse := by
  rw [correct]
  refine ⟨(subsets_nodup _ List.nodup_range).filter _,?_⟩
  simp [domain,valid,mem_subsets]

-- For n digits all equal to 7, fields p,q,r,s are independent.
theorem P17.lower (n : Nat) (out : List (List Char)) (w : Nat)
    (complete : ∀ s : List Char, s.length = n → (∀ c ∈ s, c ∈ letters 7) → s ∈ out)
    (writes : out.length ≤ w) : 4^n ≤ w := by
  have sub : words (letters 7) n ⊆ out := by
    intro s hs
    obtain ⟨l,h⟩ := (mem_words ..).mp hs
    exact complete s l h
  have b := Nat.le_trans ((words_unique _ (by decide : (letters 7).Nodup) _).length_le_of_subset sub) writes
  rw [length_words,show (letters 7).length = 4 by decide] at b
  exact b

-- For a constant string of length n+1 every subset of the n gaps
-- yields a palindrome partition. Charge one emitted record per cut list.
theorem P131.lower (n : Nat) (out : List (List Nat)) (w : Nat)
    (complete : ∀ b : List Nat, b.Sublist (List.range n) → b ∈ out)
    (writes : out.length ≤ w) : 2^n ≤ w := by
  have sub : subsets (List.range n) ⊆ out := fun _ h => complete _ ((mem_subsets ..).mp h)
  simpa using Nat.le_trans ((subsets_nodup _ List.nodup_range).length_le_of_subset sub) writes

-- Every position starts a match for the one-character pattern in a^n.
theorem P438.lower (n : Nat) (out : List Nat) (w : Nat)
    (complete : ∀ i < n, i ∈ out) (writes : out.length ≤ w) : n ≤ w := by
  have sub : List.range n ⊆ out := fun i h => complete i (List.mem_range.mp h)
  simpa using Nat.le_trans (List.nodup_range.length_le_of_subset sub) writes

end Hot100
