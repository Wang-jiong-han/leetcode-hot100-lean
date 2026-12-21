import CodewithProve.Hot100.Leftist
namespace Hot100.Leftist
open H
def push (b : Bool) (x : Int) (a : H) := meld b (rk a+2) (node 1 x nil nil) a
def top : H → Int | nil => 0 | node _ x _ _ => x
def pop (b : Bool) : H → H × Nat
  | nil => (nil,1)
  | node _ _ l r => meld b (rk l+rk r+1) l r
def both (b : Bool) (x : Int) (a : H) :=
  let t := push b x a
  let z := pop b t.1
  (top t.1,z.1,t.2+z.2+8)

theorem push_ok {b a n} (x : Int) (u : ok b a) (lim : (vals a).length < n) :
    let z := push b x a
    ok b z.1 ∧ (vals z.1).Perm (x::vals a) ∧ z.2 ≤ 20*n.log2+40 := by
  have q : ok b (node 1 x nil nil) := by simp [ok,below,vals,rk]
  obtain ⟨e,p,t⟩ := meld_ok (n:=rk a+2) q u (by change 1+_ < _;omega)
  have w := bound u lim
  exact ⟨e,p,by unfold push;omega⟩

theorem pop_ok {b a n} (u : ok b a) (ne : vals a ≠ []) (lim : (vals a).length ≤ n) :
    let z := pop b a
    ok b z.1 ∧ (top a :: vals z.1).Perm (vals a) ∧ below b (top a) (vals z.1) ∧
      z.2 ≤ 40*n.log2+20 := by
  cases a with
  | nil => exact (ne rfl).elim
  | node k x l r =>
    obtain ⟨_,_,e,f,d⟩ := u
    simp only [vals,List.length_cons,List.length_append] at lim
    obtain ⟨v,p,t⟩ := meld_ok (n:=rk l+rk r+1) e f (by omega)
    have L := bound (n:=n) e (by omega)
    have R := bound (n:=n) f (by omega)
    exact ⟨v,p.cons x,fun y m => d _ (p.mem_iff.mp m),by rw [pop];omega⟩

theorem both_ok {b a n} (x : Int) (u : ok b a) (lim : (vals a).length < n) :
    let z := both b x a
    ok b z.2.1 ∧ (z.1 :: vals z.2.1).Perm (x::vals a) ∧ below b z.1 (vals z.2.1) ∧
      z.2.2 ≤ 60*n.log2+68 := by
  obtain ⟨v,p,t⟩ := push_ok x u lim
  have l := p.length_eq
  rw [List.length_cons] at l
  obtain ⟨w,f,g,m⟩ := pop_ok (n:=n) v (by intro e;rw [e,List.length_nil] at l;omega) (by omega)
  exact ⟨w,f.trans p,g,by unfold both;dsimp only;omega⟩

theorem extremum {b a} (u : ok b a) (ne : (vals a).length > 0) :
    top a ∈ vals a ∧ below b (top a) (vals a) := by
  cases a with
  | nil => simp [vals] at ne
  | node k x l r =>
    refine ⟨List.mem_cons_self,?_⟩
    intro y h
    rcases List.mem_cons.mp h with rfl|h
    · exact Int.le_refl _
    · exact u.2.2.2.2 _ h
end Hot100.Leftist
