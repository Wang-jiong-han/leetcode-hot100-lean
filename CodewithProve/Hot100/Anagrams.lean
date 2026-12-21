import CodewithProve.Hot100.SortKeys
namespace Hot100.P49
abbrev Word := List Char
def code (c : Char) := Int.ofNat c.toNat
def key (s : Word) := (keyed code s).1
theorem canonical (a b : Word) : key a = key b ↔ a.Perm b := by
  obtain ⟨p,l,_⟩ := sortedKeys code a a.length (by have := Nat.lt_two_pow_self (n:=a.length);omega)
  obtain ⟨q,r,_⟩ := sortedKeys code b b.length (by have := Nat.lt_two_pow_self (n:=b.length);omega)
  constructor
  · intro h
    unfold key at h
    exact p.symm.trans (h.symm ▸ q)
  · intro e
    apply List.Perm.eq_of_pairwise _ l r (p.trans (e.trans q.symm))
    intro x y _ _ xy yx
    exact Char.toNat_inj.mp (Int.ofNat_inj.mp (Int.le_antisymm xy yx))

abbrev Map := Std.HashMap Word (List Word)
def lookup (s : Map) (k : Word) := s[k]?.getD []
def gather : List Word → (Map × List Word) × Nat
  | [] => ((∅,[]),2)
  | a::xs =>
    let z := gather xs
    let r := keyed code a
    let old := lookup z.1.1 r.1
    let ks := if old.isEmpty then r.1::z.1.2 else z.1.2
    ((z.1.1.insert r.1 (a::old),ks),z.2+r.2+12*a.length+14)
theorem gather_ok (s : List Word) :
    let z := gather s
    z.1.2.Nodup ∧ (∀ k, k ∈ z.1.2 ↔ ∃ x ∈ s, key x = k) ∧
    ∀ k, lookup z.1.1 k = s.filter (fun x => key x == k) := by
  induction s with
  | nil => simp [gather,lookup]
  | cons a xs ih =>
    obtain ⟨d,m,l⟩ := ih
    have prev : (lookup (gather xs).1.1 (key a)).isEmpty = true ↔ key a ∉ (gather xs).1.2 := by
      rw [l,m,List.isEmpty_iff,List.filter_eq_nil_iff]
      simp
    have out (k : Word) :
        lookup (gather (a::xs)).1.1 k = (a::xs).filter (fun x => key x == k) := by
      by_cases e : key a = k
      · subst k
        simp [gather,lookup,key];exact l (key a)
      · have he : (keyed code a).1 ≠ k := e
        simp [gather,lookup,Std.HashMap.getElem?_insert,he,key]
        exact l k
    refine ⟨?_,?_,out⟩
    · simp only [gather,show (keyed code a).1 = key a from rfl,prev]
      split <;> simp_all only [List.nodup_cons,not_false_eq_true,and_self]
    · intro k
      simp only [gather,show (keyed code a).1 = key a from rfl,prev]
      split <;> simp [m] <;> grind

theorem gather_time (s : List Word) (q : Nat) (h : ∀ x ∈ s, x.length ≤ 2^q) :
    (gather s).2 ≤ 30*s.flatten.length*q+12*s.flatten.length+20*s.length+2 ∧
    (gather s).1.2.length ≤ s.length ∧ (gather s).1.2.flatten.length ≤ s.flatten.length := by
  induction s with
  | nil => simp [gather]
  | cons a xs ih =>
    obtain ⟨u,v,w⟩ := ih (fun x hx => h x (by simp [hx]))
    obtain ⟨p,_,c⟩ := sortedKeys code a q (h a (by simp))
    simp only [gather,List.length_cons,List.flatten_cons,List.length_append,Nat.mul_add,Nat.add_mul]
    split
    · simp only [List.length_cons,List.flatten_cons,List.length_append,p.length_eq];omega
    · omega

-- Include the linear hashing cost of each key in the final traversal.
def emitGroups (s : Map) : List Word → List (List Word) × Nat
  | [] => ([],2)
  | k::ks =>
    let z := emitGroups s ks
    (lookup s k::z.1,z.2+6*k.length+6)

theorem emit_ok (s : Map) (ks : List Word) :
    emitGroups s ks = (ks.map (lookup s),6*ks.flatten.length+6*ks.length+2) := by
  induction ks <;> simp_all [emitGroups] <;> omega

def fast (s : List Word) :=
  let z := gather s
  let r := emitGroups z.1.1 z.1.2
  (r.1,z.2+r.2)
theorem verified (s : List Word) (q : Nat) (h : ∀ x ∈ s, x.length ≤ 2^q) :
    (∃ ks : List Word, ks.Nodup ∧ (∀ k, k ∈ ks ↔ ∃ x ∈ s, key x = k) ∧
      (fast s).1 = ks.map fun k => s.filter (fun x => key x == k)) ∧
    (∀ x y, key x = key y ↔ x.Perm y) ∧
    (fast s).2 ≤ 30*s.flatten.length*q+18*s.flatten.length+26*s.length+4 := by
  obtain ⟨d,m,l⟩ := gather_ok s
  obtain ⟨w,u,v⟩ := gather_time s q h
  simp only [fast,emit_ok]
  exact ⟨⟨_,d,m, List.map_inj_left.mpr (fun x _ => l x)⟩,canonical,by omega⟩
#guard (fast ["abc".toList,"foo".toList,"bac".toList]).1.length == 2
end Hot100.P49
