import CodewithProve.Hot100.Branches
namespace Hot100.P131
abbrev Word := List Char
abbrev Pieces := List Word

def ValidPieces (s : Word) (p : Pieces) := p.flatten = s ∧ ∀ w ∈ p, w ≠ []
def glue (x : Char) : Pieces → Pieces
  | [] => [[x]]
  | y::ys => (x::y)::ys
def parts : Word → List Pieces × Nat
  | [] => ([[]],2)
  | [x] => ([[[x]]],5)
  | x::y::xs =>
    let r := parts (y::xs)
    ((r.1.map ([x]::·)) ++ r.1.map (glue x),r.2+20*r.1.length+8)

theorem correctPieces (s : Word) :
    (parts s).1.Nodup ∧ (∀ p, p ∈ (parts s).1 ↔ ValidPieces s p) ∧
    (parts s).1.length ≤ 2^s.length ∧ (parts s).2 ≤ 28*2^s.length := by
  induction s using parts.induct with
  | case1 =>
    refine ⟨by simp [parts],?_,by decide,by decide⟩
    intro p; cases p <;> simp [parts,ValidPieces];grind
  | case2 x =>
    refine ⟨by simp [parts],?_,by simp [parts],by simp [parts]⟩
    intro p
    cases p with
    | nil => simp [parts,ValidPieces]
    | cons w t =>
      cases w with
      | nil => simp [parts,ValidPieces]
      | cons c cs =>
        cases t <;> simp [parts,ValidPieces] <;> grind
  | case3 x y xs ih =>
    obtain ⟨nd,m,l,w⟩ := ih
    have good (p : Pieces) (hp : p ∈ (parts (y::xs)).1) := (m p).mp hp
    have nz (p : Pieces) (hp : p ∈ (parts (y::xs)).1) : p ≠ [] := by
      have h := (good p hp).1; intro e; simp [e] at h
    rw [parts]
    refine ⟨?_,?_,?_,?_⟩
    · simp only [List.nodup_append]
      refine ⟨by simpa [List.Nodup,List.pairwise_map] using nd,?_,?_⟩
      · rw [List.Nodup,List.pairwise_map]
        apply List.Pairwise.imp_of_mem _ nd
        intro a b ha hb he e
        have := nz a ha
        have := nz b hb
        cases a <;> cases b <;> simp [glue] at * <;> grind
      · intro a ha b hb e
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
        have r := good v hv
        cases v with
        | nil => simp [ValidPieces] at r
        | cons z zs => simp [glue] at e; exact (r.2 z (by simp)) e.1
    · intro p
      simp only [List.mem_append,List.mem_map]
      constructor
      · rintro (⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)
        · obtain ⟨e,h⟩ := good _ ha
          simp [ValidPieces,e];exact h
        · obtain ⟨e,h⟩ := good _ ha
          cases a with
          | nil => simp at e
          | cons u us => simp [ValidPieces,glue,← e];exact fun v hv => h v (by simp [hv])
      · rintro ⟨e,h⟩
        cases p with
        | nil => simp at e
        | cons u us =>
          cases u with
          | nil => exact False.elim (h [] (by simp) rfl)
          | cons c cs =>
            simp only [List.flatten_cons,List.cons_append,List.cons.injEq] at e
            obtain ⟨rfl,e⟩ := e
            cases cs with
            | nil =>
              exact .inl ⟨us,(m us).mpr ⟨e,fun v hv => h _ (by simp [hv])⟩,rfl⟩
            | cons z zs =>
              exact .inr ⟨(z::zs)::us,(m _).mpr ⟨e,by simp;exact fun v hv => h v (by simp [hv])⟩,rfl⟩
    · simp only [List.length_append,List.length_map,List.length_cons,Nat.pow_succ] at l ⊢
      omega
    · have : 1 ≤ 2^(y::xs).length := Nat.pow_pos (by decide)
      rw [List.length_cons,Nat.pow_succ];simp only;omega

def pal (p : Pieces) := p.all fun w => w == w.reverse
def fast (s : Word) :=
  let r := parts s
  (r.1.filter pal,r.2+r.1.length*(18*s.length+6)+4*s.length+2)
theorem verified (s : Word) :
    (fast s).1.Nodup ∧
    (∀ p, p ∈ (fast s).1 ↔ ValidPieces s p ∧ ∀ w ∈ p, w = w.reverse) ∧
    (fast s).2 ≤ 2^s.length*(18*s.length+34)+4*s.length+2 := by
  obtain ⟨nd,m,l,w⟩ := correctPieces s
  refine ⟨nd.filter _,by simp [fast,pal,m],?_⟩
  have := Nat.mul_le_mul_right (18*s.length+6) l
  rw [show 18*s.length+34 = (18*s.length+6)+28 by omega,Nat.mul_add (2^s.length)]
  simp only [fast];omega
#guard (fast "aab".toList).1.length == 2
end Hot100.P131
