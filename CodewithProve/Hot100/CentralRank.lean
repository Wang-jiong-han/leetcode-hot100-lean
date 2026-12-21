import CodewithProve.Hot100.HeapSelect
namespace Hot100.P295
-- If k+1 of the 2k+1 elements are at most x, x cannot lie below
-- the middle value c of another sorted split.
theorem sandwich {l r a b : List Int} {x c : Int}
    (p : (l++r).Perm (a++c::b)) (h : a.length < l.length)
    (low : ∀ y ∈ l, y ≤ x) (high : ∀ y ∈ b, c ≤ y) : c ≤ x := by
  apply Int.le_of_not_gt
  intro e
  let f := fun y => decide (y ≤ x)
  have u : l.filter f = l := List.filter_eq_self.mpr (fun y m => decide_eq_true (low y m))
  have v : (c::b).filter f = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro y m
    have t : c ≤ y := by
      rcases List.mem_cons.mp m with rfl|m
      · exact Int.le_refl _
      · exact high _ m
    simp [f];omega
  have w := (p.filter f).length_eq
  rw [List.filter_append,List.filter_append,u,v,List.append_nil,List.length_append] at w
  have := List.length_filter_le f a;omega

theorem odd_rank {s a b : List Int} {c y : Int} (p : s.Perm (a++c::b))
    (eq : a.length = b.length) (low : ∀ t ∈ a, t ≤ c) (high : ∀ t ∈ b, c ≤ t)
    (h : Answer s y) : y = c+c := by
  rcases h with ⟨rfl,_⟩|⟨l,r,t,sep,u⟩
  · have := p.length_eq;simp at this
  have perm := t.trans p
  have len := perm.length_eq
  simp only [List.length_append,List.length_cons] at len
  rcases u with ⟨ll,x,m,rfl⟩|⟨ll,_⟩
  · obtain ⟨mem,mx⟩ := List.max?_eq_some_iff.mp m
    have left := sandwich perm (by omega) mx high
    have swap : (r++x::l.erase x).Perm (b++c::a) :=
      List.perm_append_comm.trans (((List.perm_cons_erase mem).symm.append_right r).trans
        (perm.trans (List.perm_middle.trans ((List.perm_append_comm.cons _).trans List.perm_middle.symm))))
    have right : x ≤ c := by
      have j := List.length_erase_of_mem mem
      have q := swap.symm.trans (List.perm_middle.trans
        ((List.perm_append_comm.cons _).trans List.perm_middle.symm))
      exact sandwich (l:=(c::a)) (r:=b)
        (List.perm_append_comm.trans q) (by rw [List.length_cons];omega)
        (fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ Int.le_refl _) (low _))
        (fun z hz => sep _ mem _ hz)
    omega
  · omega
end Hot100.P295
