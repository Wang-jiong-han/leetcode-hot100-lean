import CodewithProve.Hot100.Chains
namespace Hot100
open ThreeSum.DecisionLowerBound Probe

-- Promise families on a binary alphabet, one probe reveals a whole
-- character. Correctness is needed on the zero string and unit vectors.
abbrev cells (x : Fin n → Int) := List.ofFn x
def zeros (n : Nat) := List.replicate n (0 : Int)
theorem base_eq (n : Nat) : cells (base n) = zeros n := by
  apply List.eq_replicate_iff.mpr
  simp [cells,List.mem_ofFn,base]
theorem one_mem (p : Fin n) : 1 ∈ cells (spike p) :=
  List.mem_ofFn.mpr ⟨p,by simp [spike]⟩
theorem spike_ne (p : Fin n) : cells (spike p) ≠ zeros n := by
  intro h
  have := one_mem p
  simp [h,zeros] at this

-- Avoid requiring correctness on inputs outside the promise.
theorem on_family {n q : Nat} (t : Machine n q) (P : (Fin n → Int) → Prop)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔ P x))
    (h : ¬ P (base n)) (g : ∀ p, P (spike p)) : n ≤ q := by
  apply sensitive t
  · cases e : evaluate t (base n) with
    | false => rfl
    | true => exact False.elim (h ((ok _ (by simp [BitInput,base])).mp e))
  · intro p
    exact (ok _ (by intro i; by_cases e : i = p <;> simp [spike,e])).mpr (g p)

-- Text 0::x. A repeated-free substring of length >=2 exists exactly
-- when there are adjacent unequal characters.
def transition (s : List Int) :=
  ∃ l r : List Int, ∃ a b : Int, a ≠ b ∧ s = l ++ a::b::r

theorem transition_or_const (s : List Int) (a : Int) :
    ¬ transition (a::s) → ∀ b ∈ s, b = a := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    intro h b hb
    have e : a = x := Classical.byContradiction (fun ne => h ⟨[],xs,a,x,ne,rfl⟩)
    subst x
    rcases List.mem_cons.mp hb with rfl|hb
    · rfl
    · apply ih _ b hb
      rintro ⟨l,r,u,v,ne,eq⟩
      exact h ⟨a::l,r,u,v,ne,congrArg (a::·) eq⟩

theorem P3.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔ transition (0::cells x))) : n ≤ q := by
  apply on_family t _ ok
  · rintro ⟨l,r,a,b,h,e⟩
    have z : ∀ y ∈ 0::cells (base n), y = (0:Int) := by simp [base_eq,zeros]
    exact h ((z a (by rw [e];simp)).trans (z b (by rw [e];simp)).symm)
  · intro p
    exact Classical.byContradiction fun h => (by decide : (1:Int) ≠ 0)
      (transition_or_const _ _ h _ (one_mem p))

-- Minimum cover of "1" is nonempty.
theorem P76.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔
      ∃ a b c : List Int, cells x = a ++ b ++ c ∧ 1 ∈ b)) : n ≤ q := by
  apply on_family t _ ok
  · rintro ⟨a,b,c,e,h⟩
    have : 1 ∈ cells (base n) := by rw [e]; simp [h]
    simp [base_eq,zeros] at this
  · intro p; exact ⟨[],_,[],by simp,one_mem p⟩

-- A board of n cells and a one-letter word.
theorem P79.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔ (1 : Int) ∈ cells x)) :
    n ≤ q := by
  apply on_family t _ ok _ one_mem
  simp [base_eq,zeros]

-- The trie contains exactly one key 0^n. A failed exact lookup is observed.
theorem P208.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔ cells x ∉ [zeros n])) :
    n ≤ q := by
  apply on_family t _ ok
  · simp [base_eq]
  · intro p; simp [spike_ne p]

-- A full-length palindrome in x ++ 0^n forces the entire left half to be zero.
theorem P5.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔
      cells x ++ zeros n ≠ (cells x ++ zeros n).reverse)) : n ≤ q := by
  apply on_family t _ ok
  · simp [base_eq,zeros]
  · intro p e
    have he := congrArg (List.take n) e
    apply spike_ne p
    have left (a b : List Int) (h : a.length = n) : (a++b).take n = a := by
      rw [← h,List.take_left]
    rw [List.reverse_append,left _ _ (by simp [cells]),left _ _ (by simp [zeros])] at he
    simpa [zeros] using he

-- Dictionary consists solely of the word [0].
theorem P139.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔
      ¬ ∃ parts : List (List Int), parts.flatten = cells x ∧ ∀ w ∈ parts, w = [0])) :
    n ≤ q := by
  apply on_family t _ ok
  · intro h
    apply h
    have flat (l : List Int) : (l.map fun i => [i]).flatten = l := by
      induction l <;> simp_all
    refine ⟨(cells (base n)).map (fun i => [i]),flat _,?_⟩
    simp [base_eq,zeros]
  · rintro p ⟨parts,h,hp⟩
    obtain ⟨w,hw,hm⟩ := List.mem_flatten.mp (h.symm ▸ one_mem p : 1 ∈ parts.flatten)
    simp [hp w hw] at hm

theorem P1143.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔ ¬ ∃ s : List Int,
      s.Sublist (cells x) ∧ s.Sublist (zeros n) ∧ s.length = n)) : n ≤ q := by
  apply on_family t _ ok
  · simp [base_eq]
    exact ⟨zeros n,by simp [zeros]⟩
  · rintro p ⟨s,a,b,h⟩
    exact spike_ne p ((a.eq_of_length (by simp [cells,h])).symm.trans
      (b.eq_of_length (by simp [zeros,h])))

-- Edit operations have strictly positive charge. Distance > 0 is inequivalence.
def symbol (x : Int) := if x == 0 then 'a' else 'b'
theorem P72.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔
      ∀ ops, edit ((cells x).map symbol) ((zeros n).map symbol) ops ≠ some 0)) :
    n ≤ q := by
  apply on_family t _ ok
  · intro h
    rw [base_eq] at h
    have refl (a : List Char) : edit a a (List.replicate a.length 3) = some 0 := by
      induction a with
      | nil => simp [edit]
      | cons x xs ih => simp [List.replicate_succ,edit,ih]
    exact h _ (refl _)
  · intro p ops e
    have eq : ∀ (xs ys : List Char) (cmd : List Nat), edit xs ys cmd = some 0 → xs = ys := by
      intro xs ys cmd
      induction cmd generalizing xs ys with
      | nil => cases xs <;> cases ys <;> simp [edit]
      | cons c cs ih =>
        cases xs <;> cases ys <;> rw [edit.eq_def] <;> split <;>
          simp_all <;> grind
    have he := eq _ _ _ e
    have hm : 'b' ∈ (cells (spike p)).map symbol := List.mem_map.mpr ⟨1,one_mem p,rfl⟩
    simp [he,zeros,symbol] at hm

-- Each bit chooses () or ((. Full-length validity is necessary and sufficient
-- for the longest valid segment to have length 2*n.
theorem P32.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, evaluate t x = true ↔ ¬ P20.Valid (P20.encode (cells x))) : n ≤ q :=
  P20.lower _ ok


-- a x a b. The two final symbols force any legal cut to be just before b.
theorem P763.lower {n q : Nat} (t : Machine n q)
    (ok : ∀ x, BitInput x → (evaluate t x = true ↔ ¬ ∃ l r : List Int,
      0 :: (cells x ++ [0,1]) = l ++ r ∧ l ≠ [] ∧ r ≠ [] ∧ ∀ c ∈ l, c ∉ r)) : n ≤ q := by
  apply on_family t _ ok
  · intro h
    apply h
    refine ⟨0::(cells (base n)++[0]),[1],by simp,by simp,by simp,?_⟩
    simp [base_eq,zeros]; grind
  · rintro p ⟨l,r,he,hl,hr,hd⟩
    have a : 0 ∈ l := by
      cases l with
      | nil => contradiction
      | cons x l => simp at he; simp [he.1.symm]
    have nr : 0 ∉ r.reverse := by simpa using hd _ a
    have rev := congrArg List.reverse he
    rw [List.reverse_append] at rev
    cases h : r.reverse with
    | nil => simp at h; contradiction
    | cons x tail =>
      cases tail with
      | nil =>
        have hh := congrArg List.reverse h
        simp at hh
        subst r
        simp at rev
        have hx : x = 1 := rev.1.symm
        subst x
        have hl' : l = 0::(cells (spike p) ++ [0]) := by
          have eq : l ++ [1] = (0::(cells (spike p) ++ [0])) ++ [1] := by simpa using he.symm
          exact List.append_cancel_right eq
        exact hd 1 (by rw [hl']; simp [one_mem]) (by simp)
      | cons y tail =>
        simp [h] at rev nr
        grind
end Hot100
