import CodewithProve.Hot100.Islands
namespace Hot100.P207
open Net
abbrev Table := Std.HashMap Nat Nat
def deg (m : Table) (x : Nat) := m[x]?.getD 0
def histogram : Nodes → Table
  | [] => ∅
  | x::xs =>
    let d := histogram xs
    d.insert x (deg d x+1)
theorem degrees (s : Nodes) (x : Nat) : deg (histogram s) x = s.count x := by
  induction s with
  | nil => simp [histogram,deg]
  | cons y ys ih =>
    unfold deg at *
    by_cases e : y = x <;> simp [histogram,deg,Std.HashMap.getElem?_insert,e,ih]

-- Decrement the outgoing edges, recording precisely the transitions to
-- zero. This also handles repeated parallel edges.
def release (d : Table) : Nodes → Table × Nodes × Nat
  | [] => (d,[],2)
  | x::xs =>
    let v := deg d x - 1
    let z := release (d.insert x v) xs
    (z.1,if v = 0 then x::z.2.1 else z.2.1,z.2.2+15)

theorem released (d : Table) (l rest : Nodes)
    (h : ∀ x, deg d x = (l++rest).count x) :
    let z := release d l
    (∀ x, deg z.1 x = rest.count x) ∧ z.2.1.Nodup ∧
    (∀ x, x ∈ z.2.1 ↔ x ∈ l ∧ x ∉ rest) ∧ z.2.2 = 15*l.length+2 ∧
    z.2.1.length ≤ l.length := by
  induction l generalizing d with
  | nil => simp [release];simpa using h
  | cons y ys ih =>
    let v := deg d y-1
    have step (x : Nat) : deg (d.insert y v) x = (ys++rest).count x := by
      have e := h x
      rw [List.cons_append,List.count_cons] at e
      unfold deg at *
      by_cases he : y = x
      · subst y;unfold v;unfold deg;simp [e]
      · simp [Std.HashMap.getElem?_insert,he,e]
    have iff : v = 0 ↔ y ∉ ys ∧ y ∉ rest := by
      unfold v
      rw [h,List.cons_append,List.count_cons]
      simp [← List.count_eq_zero]
    obtain ⟨u,nd,e,w,l⟩ := ih _ step
    rw [release]
    change (∀ x, deg (release (d.insert y v) ys).1 x = _) ∧ _
    refine ⟨u,?_,?_,by simp only [List.length_cons];unfold v at w;omega,?_⟩
    · change (if v = 0 then y::(release (d.insert y v) ys).2.1 else _).Nodup
      split
      · exact List.nodup_cons.mpr ⟨by rw [e];grind,nd⟩
      · exact nd
    · intro x; unfold v at e iff
      simp only [List.mem_cons]; split <;> simp only [List.mem_cons,e] <;> grind
    · unfold v at l
      simp only [List.length_cons];split <;> (try simp only [List.length_cons]) <;> omega

def Schedule (g : Edges) (s : Nodes) :=
  ∃ l : Nodes, l.Perm s ∧ (∀ x ∈ l, x ∉ g x) ∧ l.Pairwise (fun x y => x ∉ g y)
theorem remove (g : Edges) (s : Nodes) (x : Nat) (h : x ∈ s) (zero : x ∉ s.flatMap g) :
    Schedule g s ↔ Schedule g (s.erase x) := by
  constructor
  · rintro ⟨l,p,u,v⟩
    exact ⟨_,p.erase x,fun y hy => u _ (List.mem_of_mem_erase hy),v.sublist List.erase_sublist⟩
  · rintro ⟨l,p,u,v⟩
    have z (y : Nat) (hy : y ∈ s) : x ∉ g y := fun hx => zero (List.mem_flatMap.mpr ⟨_,hy,hx⟩)
    refine ⟨x::l,(p.cons x).trans (List.perm_cons_erase h).symm,?_,?_⟩
    · intro y hy;rcases List.mem_cons.mp hy with rfl|m
      · exact z _ h
      · exact u _ m
    · exact List.pairwise_cons.mpr ⟨fun y hy => z _ (List.mem_of_mem_erase (p.mem_iff.mp hy)),v⟩

theorem sourceExists (g : Edges) (s : Nodes) (h : Schedule g s) (ne : s ≠ []) :
    ∃ v ∈ s, v ∉ s.flatMap g := by
  obtain ⟨l,p,u,o⟩ := h
  cases l with
  | nil => simp at p;contradiction
  | cons x xs =>
    refine ⟨x,p.mem_iff.mp (by simp),?_⟩
    intro hx
    obtain ⟨y,hy,z⟩ := List.mem_flatMap.mp hx
    rcases List.mem_cons.mp (p.mem_iff.mpr hy) with rfl|h
    · exact u _ (by simp) z
    · exact (List.pairwise_cons.mp o).1 _ h z
end Hot100.P207
