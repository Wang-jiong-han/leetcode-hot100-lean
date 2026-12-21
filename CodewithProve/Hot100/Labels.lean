import CodewithProve.Hot100.Substring
namespace Hot100.P763
abbrev Text := List Char
abbrev EndMap := Std.HashMap Char Nat
def lastPos (m : EndMap) (x : Char) := m[x]?.getD 0
def Safe (s : Text) (k : Nat) := ∀ x ∈ s.take k, x ∉ s.drop k
def ends (i : Nat) : List Nat → List Nat
  | [] => []
  | d::ds => (i+d)::ends (i+d) ds
@[simp] theorem ends_size (i : Nat) (ds : List Nat) : (ends i ds).length = ds.length := by
  induction ds generalizing i <;> simp_all [ends]

def walk (m : EndMap) (i low high : Nat) : Text → List Nat × Nat
  | [] => ([],2)
  | x::xs =>
    let b := max high (lastPos m x)
    if b ≤ i+1 then
      let r := walk m (i+1) (i+1) b xs
      ((i+1-low)::r.1,r.2+14)
    else
      let r := walk m (i+1) low b xs
      (r.1,r.2+14)

def Last (s : Text) (m : EndMap) := ∀ x k, lastPos m x ≤ k ↔ x ∉ s.drop k
theorem positions (s : Text) : Last s (P3.sweep s.reverse).pos := by
  intro x k
  have h := P3.before s.reverse ((s.drop k).reverse)
    (by rw [List.reverse_drop];apply List.take_prefix) x
  rw [List.length_reverse,List.length_drop,List.mem_reverse] at h
  rw [lastPos,(P3.lookup s.reverse).2.2,List.length_reverse,h];omega

def Bound (s : Text) (i h : Nat) :=
  ∀ k ≥ i, h ≤ k ↔ ∀ x ∈ s.take i, x ∉ s.drop k

theorem sweep (s : Text) (m : EndMap) (p : Last s m) (xs : Text) (i lo hi : Nat)
    (e : s.drop i = xs) (le : lo ≤ i) (limit : i ≤ s.length) (b : Bound s i hi) :
    let r := walk m i lo hi xs
    (ends lo r.1).Pairwise (· < ·) ∧
    (∀ k, k ∈ ends lo r.1 ↔ i < k ∧ k ≤ s.length ∧ Safe s k) ∧
    r.2 = 14*xs.length+2 := by
  induction xs generalizing i lo hi with
  | nil =>
    have : s.length ≤ i := by simpa using e
    simp [walk,ends];intros;omega
  | cons x xs ih =>
    have hl := congrArg List.length e
    rw [List.length_drop,List.length_cons] at hl
    have lt : i < s.length := by omega
    rw [List.drop_eq_getElem_cons lt] at e
    obtain ⟨ex,tail⟩ := List.cons.inj e
    let v := max hi (lastPos m x)
    have next : Bound s (i+1) v := by
      intro k hk
      rw [List.take_add_one,List.getElem?_eq_getElem lt,ex]
      simp only [v,Nat.max_le,b k (by omega),p x k,Option.toList_some,List.mem_append,
        List.mem_singleton]
      grind
    have eq : v ≤ i+1 ↔ Safe s (i+1) := next _ (by omega)
    rw [walk]
    simp only
    split
    · rename_i h
      obtain ⟨nd,u,c⟩ := ih (i+1) (i+1) v tail (by omega) lt next
      have he := eq.mp h
      simp only [ends,show lo+(i+1-lo) = i+1 by omega,List.pairwise_cons,List.mem_cons,
        List.length_cons]
      refine ⟨⟨fun k hk => ((u k).mp hk).1,nd⟩,?_,by unfold v at c;omega⟩
      intro k;unfold v at u;rw [u];grind
    · rename_i h
      obtain ⟨nd,u,c⟩ := ih (i+1) lo v tail (by omega) lt next
      have he := mt eq.mpr h
      refine ⟨nd,?_,by simp only [List.length_cons];unfold v at c;omega⟩
      intro k;unfold v at u;simp only [u];grind

def fast (s : Text) :=
  let p := P3.sweep s.reverse
  let r := walk p.pos 0 0 0 s
  (r.1,p.cost+r.2+5*s.length+3)

theorem verified (s : Text) :
    (ends 0 (fast s).1).Pairwise (· < ·) ∧
    (∀ k, k ∈ ends 0 (fast s).1 ↔ 0 < k ∧ k ≤ s.length ∧ Safe s k) ∧
    (∀ ds, (ends 0 ds).Nodup → (∀ k ∈ ends 0 ds, 0 < k ∧ k ≤ s.length ∧ Safe s k) →
       ds.length ≤ (fast s).1.length) ∧ (fast s).2 = 33*s.length+8 := by
  obtain ⟨d,u,c⟩ := sweep _ _ (positions s) s 0 0 0 (by simp) (by omega) (by omega)
    (by simp [Bound])
  refine ⟨d,u,?_,?_⟩
  · intro ds nd ok
    have h : ends 0 ds ⊆ ends 0 (fast s).1 := fun k hk => (u k).mpr (ok k hk)
    simpa using nd.length_le_of_subset h
  · simp only [fast,(P3.lookup ..).2.1,List.length_reverse,c];omega
#guard (fast "ababcbacadefegdehijhklij".toList).1 == [9,7,8]
end Hot100.P763
