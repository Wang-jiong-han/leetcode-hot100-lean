import CodewithProve.Hot100.Priority
namespace Hot100.P295
open Leftist
def cross (l r : List Int) := ∀ x ∈ l, ∀ y ∈ r, x ≤ y
structure Model (a : List Int) (l r : H) (odd : Bool) : Prop where
  lo : ok true l
  hi : ok false r
  perm : (vals l++vals r).Perm a
  sep : cross (vals l) (vals r)
  len : (vals l).length = (vals r).length + odd.toNat

theorem splitMax {a l r t : List Int} {x v : Int}
    (p : (l++r).Perm a) (s : cross l r)
    (q : (v::t).Perm (x::l)) (h : below true v t) :
    (t++v::r).Perm (x::a) ∧ cross t (v::r) := by
  refine ⟨List.perm_middle.trans ((q.append_right r).trans (p.cons x)),?_⟩
  intro y m z n
  have hy : y ≤ v := by have := h _ m;simp [key] at this;exact this
  rcases List.mem_cons.mp n with rfl|nz
  · exact hy
  · rcases List.mem_cons.mp (q.mem_iff.mp List.mem_cons_self) with e|e
    · subst v
      exact s _ (q.cons_inv.mem_iff.mp m) _ nz
    · exact Int.le_trans hy (s _ e _ nz)

def add (x : Int) (l r : H) (odd : Bool) : H × H × Nat :=
  let z := both true x l
  if odd then
    let w := push false z.1 r
    (z.2.1,w.1,z.2.2+w.2+9)
  else
    let w := both false z.1 r
    let t := push true w.1 z.2.1
    (t.1,w.2.1,z.2.2+w.2.2+t.2+12)

theorem add_ok {a l r odd n} (x : Int) (u : Model a l r odd) (lim : a.length < n) :
    let z := add x l r odd
    Model (x::a) z.1 z.2.1 (!odd) ∧ z.2.2 ≤ 140*n.log2+188 := by
  have sz := u.perm.length_eq
  rw [List.length_append] at sz
  obtain ⟨v,p,h,m⟩ := both_ok (n:=n) x u.lo (by omega)
  obtain ⟨q,s⟩ := splitMax u.perm u.sep p h
  have len := p.length_eq
  simp only [List.length_cons,Nat.succ.injEq] at len
  have bal := u.len
  cases odd with
  | true =>
    obtain ⟨e,f,t⟩ := push_ok (n:=n) (both true x l).1 u.hi (by omega)
    have k := f.length_eq
    rw [List.length_cons] at k
    refine ⟨⟨v,e,((f.append_left _).trans q),fun y hy b hb => s _ hy _ (f.mem_iff.mp hb),?_⟩,?_⟩
    · simp only [add,↓reduceIte,Bool.not_true,Bool.toNat_false,Bool.toNat_true] at *;omega
    · simp only [add,↓reduceIte];omega
  | false =>
    obtain ⟨e,f,h',t⟩ := both_ok (n:=n) (both true x l).1 u.hi (by omega)
    obtain ⟨c,d,w⟩ := push_ok (n:=n) (both false (both true x l).1 r).1 v (by omega)
    have k := f.length_eq
    have j := d.length_eq
    simp only [List.length_cons] at k j
    have fp := (f.append_left (vals (both true x l).2.1)).trans q
    refine ⟨⟨c,e,((d.append_right _).trans (List.perm_middle.symm.trans fp)),?_,?_⟩,?_⟩
    · intro y hy z hz
      rcases List.mem_cons.mp (d.mem_iff.mp hy) with hy|hy
      · subst y;exact h' _ hz
      · exact s _ hy _ (f.mem_iff.mp (List.mem_cons_of_mem _ hz))
    · simp only [add,Bool.false_eq_true,↓reduceIte,Bool.not_false,Bool.toNat_true,Bool.toNat_false] at *;omega
    · simp only [add,Bool.false_eq_true,↓reduceIte];omega
end Hot100.P295
