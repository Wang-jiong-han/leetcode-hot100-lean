import CodewithProve.Hot100.Histories
namespace Hot100.P146
-- The physical log stores hits as well as writes, most recent first.
-- Only the first occurrence of each key belongs to the logical cache.
def recent : Store → Store
  | [] => []
  | (k,v)::xs => touch (recent xs) k v

private theorem head_lookup (a : Store) (k v i : Nat) :
    ((k,v)::a).lookup i = if i = k then some v else a.lookup i := by
  rw [List.lookup_cons];split <;> simp_all

theorem filtered (a : Store) (k i : Nat) (hi : i ≠ k) :
    (a.filter fun p => p.1 != k).lookup i = a.lookup i := by
  induction a with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨x,v⟩
    by_cases h : x = k
    · simp [h,hi,ih,head_lookup]
    · simp [h,ih,head_lookup]

theorem lookup_touch (a : Store) (k v i : Nat) :
    (touch a k v).lookup i = if k = i then some v else a.lookup i := by
  by_cases h : i = k
  · subst i;simp [touch]
  · simp [touch,h,Ne.symm h,filtered _ _ _ h,head_lookup]

theorem recent_lookup (a : Store) (i : Nat) : (recent a).lookup i = a.lookup i := by
  induction a with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k,v⟩
    by_cases e : i = k <;> simp [recent,lookup_touch,ih,head_lookup,e,eq_comm]

theorem recent_unique (a : Store) : (recent a).Pairwise (fun x y => x.1 ≠ y.1) := by
  induction a with
  | nil => exact .nil
  | cons p ps ih => exact unique (cap:=(recent ps).length) ⟨Nat.le_refl _,ih⟩ _ _

theorem touch_length {a : Store} (k v : Nat) (d : a.Pairwise (fun x y => x.1 ≠ y.1)) :
    (touch a k v).length = a.length + if a.lookup k = none then 1 else 0 := by
  induction a with
  | nil => simp [touch]
  | cons p ps ih =>
    rcases p with ⟨x,w⟩
    obtain ⟨h,u⟩ := List.pairwise_cons.mp d
    by_cases e : x = k
    · subst x
      have f : ps.filter (fun p => p.1 != k) = ps :=
        List.filter_eq_self.mpr (fun p hp => by simp [Ne.symm (h p hp)])
      simp [touch,f]
    · have z := ih u
      rw [head_lookup,ite_eq_right (Ne.symm e)]
      simp [touch,e] at z ⊢
      omega

theorem recent_snoc (a : Store) (k v : Nat) :
    recent (a++[(k,v)]) =
      if a.lookup k = none then recent a ++ [(k,v)] else recent a := by
  induction a with
  | nil => simp [recent,touch]
  | cons p ps ih =>
    rcases p with ⟨x,w⟩
    by_cases e : x = k
    · subst x;simp [recent,ih,touch];split <;> simp
    · cases h : ps.lookup k <;> simp [recent,ih,touch,h,Ne.symm e,head_lookup]

def occ (a : Store) (k : Nat) := (a.map Prod.fst).count k
theorem absent (a : Store) (k : Nat) : occ a k = 0 ↔ a.lookup k = none := by
  rw [occ,List.count_eq_zero,List.lookup_eq_none_iff]
  simp only [List.mem_map,bne_iff_ne];constructor
  · exact fun h p m e => h ⟨p,m,e.symm⟩
  · rintro h ⟨p,m,e⟩;exact h p m e.symm
theorem count_add (a : Store) (k v i : Nat) :
    occ ((k,v)::a) i = occ a i + (if k = i then 1 else 0) ∧
    occ (a++[(k,v)]) i = occ a i + if k = i then 1 else 0 := by
  simp [occ,List.count_append,List.count_cons]
end Hot100.P146
