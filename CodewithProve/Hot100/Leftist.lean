import CodewithProve.Hot100.Courses
namespace Hot100.Leftist
inductive H where
  | nil
  | node (rank : Nat) (v : Int) (l r : H)
open H
def rk : H → Nat | nil => 0 | node k _ _ _ => k
def vals : H → List Int | nil => [] | node _ x l r => x :: (vals l ++ vals r)
def key (b : Bool) (v : Int) := if b then -v else v
def below (b : Bool) (x : Int) (l : List Int) := ∀ y ∈ l, key b x ≤ key b y
def ok (b : Bool) : H → Prop
  | nil => True
  | node k x l r => k = rk r+1 ∧ rk r ≤ rk l ∧ ok b l ∧ ok b r ∧ below b x (vals l ++ vals r)

theorem cells {b h} (v : ok b h) : 2^rk h ≤ (vals h).length+1 := by
  induction h with
  | nil => simp [rk,vals]
  | node k x l r a c =>
    obtain ⟨rfl,e,u,w,_⟩ := v
    have left := Nat.le_trans (Nat.pow_le_pow_right (n:=2) (by decide) e) (a u)
    have right := c w
    change 2^(rk r+1) ≤ _
    simp only [Nat.pow_succ,vals,List.length_cons,List.length_append];omega

theorem bound {b h n} (v : ok b h) (l : (vals h).length < n) : rk h ≤ n.log2 :=
  (Nat.le_log2 (by omega)).mpr (Nat.le_trans (cells v) l)

def link (x : Int) (l r : H) : H :=
  if rk r ≤ rk l then node (rk r+1) x l r else node (rk l+1) x r l

theorem link_ok {b x l r} (a : ok b l) (c : ok b r) (d : below b x (vals l ++ vals r)) :
    ok b (link x l r) ∧ (vals (link x l r)).Perm (x::(vals l++vals r)) := by
  unfold link;split
  · exact ⟨⟨rfl,by assumption,a,c,d⟩,.refl _⟩
  · exact ⟨⟨rfl,by omega,c,a,fun y m => d y (List.perm_append_comm.mem_iff.mp m)⟩,
      List.perm_append_comm.cons x⟩

def meld (b : Bool) : Nat → H → H → H × Nat
  | 0, _, _ => (nil,2)
  | _+1, nil, h | _+1,h,nil => (h,3)
  | n+1, a@(node _ x l r), c@(node _ y s t) =>
    if key b x ≤ key b y then
      let z := meld b n r c
      (link x l z.1,z.2+20)
    else
      let z := meld b n t a
      (link y s z.1,z.2+20)

private theorem wrap {b k x l r c h}
    (a : ok b (node k x l r)) (d : below b x (vals c))
    (u : ok b h) (p : (vals h).Perm (vals r ++ vals c)) :
    ok b (link x l h) ∧ (vals (link x l h)).Perm (vals (node k x l r) ++ vals c) := by
  obtain ⟨_,_,ol,_,first⟩ := a
  have e := p.append_left (vals l)
  rw [← List.append_assoc] at e
  obtain ⟨v,p'⟩ := link_ok ol u (x:=x) (by
    intro y m
    rcases List.mem_append.mp (e.mem_iff.mp m) with m|m
    · exact first _ m
    · exact d _ m)
  exact ⟨v,p'.trans (e.cons x)⟩

private theorem under {b k y s t x} (a : ok b (node k y s t)) (h : key b x ≤ key b y) :
    below b x (vals (node k y s t)) := by
  intro v m
  rcases List.mem_cons.mp m with rfl|m
  · exact h
  · have u := a.2.2.2.2 _ m;omega

theorem meld_ok {b n a c} (u : ok b a) (v : ok b c) (room : rk a+rk c < n) :
    let z := meld b n a c
    ok b z.1 ∧ (vals z.1).Perm (vals a++vals c) ∧ z.2 ≤ 20*n := by
  induction n generalizing a c with
  | zero => omega
  | succ n ih =>
    cases a with
    | nil => simp only [meld,vals,List.nil_append];exact ⟨v,.refl _,by omega⟩
    | node k x l r =>
      cases c with
      | nil => simp only [meld,vals,List.append_nil];exact ⟨u,.refl _,by omega⟩
      | node j y s t =>
        have k' := u.1
        have j' := v.1
        rw [meld];split
        · obtain ⟨o,p,w⟩ := ih u.2.2.2.1 v (by simp only [rk] at *;omega)
          obtain ⟨o',p'⟩ := wrap u (under v (by assumption)) o p
          exact ⟨o',p',by dsimp only;omega⟩
        · obtain ⟨o,p,w⟩ := ih v.2.2.2.1 u (by simp only [rk] at *;omega)
          obtain ⟨o',p'⟩ := wrap v (under u (by omega)) o p
          exact ⟨o',p'.trans List.perm_append_comm,by dsimp only;omega⟩
end Hot100.Leftist
