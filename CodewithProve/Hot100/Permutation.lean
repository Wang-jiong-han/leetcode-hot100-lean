import CodewithProve.Hot100.Decode
namespace Hot100.P31
abbrev Seq := List Int
def Up (s : Seq) := s.Pairwise (· ≤ ·)
def Down (s : Seq) := s.Pairwise (· ≥ ·)

theorem extreme (s t : Seq) (p : s.Perm t) :
    (Up s → ¬t < s) ∧ (Down s → ¬s < t) := by
  induction s generalizing t with
  | nil =>
    have e := p.length_eq
    cases t <;> simp_all
  | cons x xs ih =>
    cases t with
    | nil => simp at p
    | cons y ys =>
      have hy : y ∈ x::xs := p.mem_iff.mpr (by simp)
      simp only [List.mem_cons] at hy
      by_cases e : x = y
      · subst y
        obtain ⟨l,r⟩ := ih ys p.cons_inv
        simp only [List.cons_lt_cons_iff,Up,Down,List.pairwise_cons] at *
        grind
      · simp only [List.cons_lt_cons_iff,Up,Down,List.pairwise_cons]
        grind

-- Replace the smallest key strictly above x by x in an ascending suffix.
def replaceKey (x : Int) : Seq → Int × Seq × Nat
  | [] => (x,[],2)
  | y::ys =>
    if x < y then (y,x::ys,5) else
      let z := replaceKey x ys
      (z.1,y::z.2.1,z.2.2+6)

theorem replacement (x : Int) (s : Seq) (ord : Up s) (existsKey : ∃ y ∈ s, x < y) :
    let z := replaceKey x s
    (z.1::z.2.1).Perm (x::s) ∧ x < z.1 ∧ Up z.2.1 ∧
    (∀ a ∈ s, x < a → z.1 ≤ a) ∧ z.2.2 ≤ 6*s.length+2 := by
  induction s with
  | nil => simp at existsKey
  | cons y ys ih =>
    obtain ⟨hy,ho⟩ := List.pairwise_cons.mp ord
    rw [replaceKey];split
    · refine ⟨.swap ..,by assumption,List.pairwise_cons.mpr ⟨?_,ho⟩,?_,by simp;omega⟩
      · intro z hz;have := hy z hz;omega
      · intro z hz;rcases List.mem_cons.mp hz with rfl|h
        · simp
        · exact fun _ => hy _ h
    · rename_i e
      obtain ⟨a,ha,lt⟩ := existsKey
      have m : a ∈ ys := (List.mem_cons.mp ha).resolve_left (by omega)
      obtain ⟨p,u,d,l,w⟩ := ih ho ⟨a,m,lt⟩
      simp only [List.length_cons]
      refine ⟨(List.Perm.swap ..).trans ((p.cons y).trans (.swap ..)),u,
        List.pairwise_cons.mpr ⟨?_,d⟩,?_,by omega⟩
      · intro v hv
        have h := p.mem_iff.mp (List.mem_cons_of_mem _ hv)
        rcases List.mem_cons.mp h with rfl|h
        · omega
        · exact hy v h
      · intro v hv gt
        exact l v ((List.mem_cons.mp hv).resolve_left (by omega)) gt

def Next (a b : Seq) :=
  b.Perm a ∧ a < b ∧ ∀ u : Seq, u.Perm a → a < u → ¬u < b

theorem pivot (x : Int) (a : Seq) (h : Down a) (e : ∃ y ∈ a, x < y) :
    let z := replaceKey x a.reverse
    Next (x::a) (z.1::z.2.1) ∧ z.2.2 ≤ 6*a.length+2 := by
  obtain ⟨p,gt,d,low,c⟩ := replacement x a.reverse (List.pairwise_reverse.mpr h) (by simpa)
  have perm := p.trans ((List.reverse_perm a).cons x)
  refine ⟨⟨perm,List.cons_lt_cons_iff.mpr (.inl gt),?_⟩,by simpa using c⟩
  intro u pu hu
  cases u with
  | nil => exact False.elim (List.not_lt_nil _ hu)
  | cons v vs =>
    rcases List.cons_lt_cons_iff.mp hu with hv|⟨rfl,lt⟩
    · have mem : v ∈ x::a := pu.mem_iff.mp (by simp)
      have l := low v (List.mem_reverse.mpr ((List.mem_cons.mp mem).resolve_left (by omega))) hv
      intro smaller
      rcases List.cons_lt_cons_iff.mp smaller with lt|⟨eq,lt⟩
      · omega
      · subst v
        exact (extreme _ _ (perm.trans pu.symm).cons_inv).1 d lt
    · exact False.elim ((extreme _ _ pu.symm.cons_inv).2 h lt)

def advance : Seq → Option Seq × Nat
  | [] => (none,2)
  | x::xs =>
    let r := advance xs
    match r.1 with
    | some ys => (some (x::ys),r.2+6)
    | none =>
      if x < xs.headD x then
        let z := replaceKey x xs.reverse
        (some (z.1::z.2.1),r.2+z.2.2+5*xs.length+8)
      else (none,r.2+6)

theorem advances (a : Seq) :
    match (advance a).1 with
    | none => Down a ∧ (advance a).2 ≤ 6*a.length+2
    | some b => Next a b ∧ (advance a).2 ≤ 20*a.length+2 := by
  induction a with
  | nil => simp [advance,Down]
  | cons x xs ih =>
    rw [advance]
    cases e : (advance xs).1 with
    | none =>
      simp only [e] at ih ⊢
      obtain ⟨d,w⟩ := ih
      by_cases h : x < xs.headD x <;> simp only [h,↓reduceIte]
      · have m : ∃ y ∈ xs, x < y := by
          cases xs with
          | nil => simp at h
          | cons y ys => exact ⟨y,by simp,h⟩
        obtain ⟨p,c⟩ := pivot x xs d m
        exact ⟨p,by simp only [List.length_cons];omega⟩
      · refine ⟨List.pairwise_cons.mpr ⟨?_,d⟩,by simp only [List.length_cons];omega⟩
        cases xs with
        | nil => simp
        | cons y ys =>
          have := (List.pairwise_cons.mp d).1
          simp [List.headD] at h
          intro v hv; simp at hv;grind
    | some b =>
      simp only [e] at ih ⊢
      obtain ⟨⟨p,l,u⟩,w⟩ := ih
      refine ⟨⟨p.cons x,List.cons_lt_cons_iff.mpr (.inr ⟨rfl,l⟩),?_⟩,by simp only [List.length_cons];omega⟩
      intro y hy lt gt
      cases y with
      | nil => exact List.not_lt_nil _ lt
      | cons z zs =>
        rw [List.cons_lt_cons_iff] at lt gt
        have eq : x = z := by grind
        subst z
        exact u zs hy.cons_inv (by grind) (by grind)

def fast (a : Seq) :=
  let z := advance a
  match z.1 with
  | none => (a.reverse,z.2+5*a.length+3)
  | some b => (b,z.2+2)
theorem verified (a : Seq) :
    (Next a (fast a).1 ∨ ((fast a).1.Perm a ∧
      ∀ b : Seq, b.Perm a → ¬a < b ∧ ¬b < (fast a).1)) ∧ (fast a).2 ≤ 20*a.length+5 := by
  have h := advances a
  cases e : (advance a).1 <;> simp only [fast,e] at h ⊢
  · have p := List.reverse_perm a
    exact ⟨.inr ⟨p,fun b hb => ⟨(extreme _ _ hb.symm).2 h.1,
      (extreme _ _ (p.trans hb.symm)).1 (List.pairwise_reverse.mpr h.1)⟩⟩,by omega⟩
  · exact ⟨.inl h.1,by omega⟩
#guard (fast [1,5,1]).1 == [5,1,1]
#guard (fast [3,2,1]).1 == [1,2,3]
end Hot100.P31
