import CodewithProve.Hot100.Water
namespace Hot100.Amount
-- Dynamic programming over a directed acyclic graph on prefix lengths.
-- edges i lists the possible positive final step lengths for endpoint i.
abbrev Edges := Nat → List Nat
abbrev Cell := Option Nat
abbrev Row := Array Cell
def Good (p : Nat → Prop) : Cell → Prop
  | none => ∀ k, ¬p k
  | some x => p x ∧ ∀ k, p k → x ≤ k

def cheaper : Cell → Cell → Cell
  | none,y => y
  | x,none => x
  | some x,some y => some (min x y)
theorem union {p q : Nat → Prop} {x y} (a : Good p x) (b : Good q y) :
    Good (fun k => p k ∨ q k) (cheaper x y) := by
  cases x <;> cases y <;> simp only [Good,cheaper] at * <;> grind

theorem plus {p : Nat → Prop} {x} (a : Good p x) :
    Good (fun k => ∃ j, p j ∧ k = j+1) (x.map (·+1)) := by
  cases x <;> simp [Good] at * <;> grind

def get (r : Row) (i : Nat) := r[i]?.getD none
def relax (r : Row) (i : Nat) : List Nat → Cell × Nat
  | [] => (none,2)
  | d::ds =>
    let z := relax r i ds
    if 0 < d ∧ d ≤ i then (cheaper ((get r (i-d)).map (·+1)) z.1,z.2+12)
    else (z.1,z.2+4)

def Via (p : Nat → Nat → Prop) (i d k : Nat) :=
  0 < d ∧ d ≤ i ∧ ∃ j, p (i-d) j ∧ k = j+1
theorem relaxed (p : Nat → Nat → Prop) (r : Row) (i : Nat)
    (h : ∀ j < i, Good (p j) (get r j)) (ds : List Nat) :
    Good (fun k => ∃ d ∈ ds, Via p i d k) (relax r i ds).1 ∧
    (relax r i ds).2 ≤ 12*ds.length+2 := by
  induction ds with
  | nil => simp [relax,Good]
  | cons d ds ih =>
    rw [relax]
    have e : (fun k => ∃ a ∈ d::ds, Via p i a k) =
        (fun k => Via p i d k ∨ ∃ a ∈ ds, Via p i a k) := by
      funext k; simp
    rw [e]
    split
    · rename_i hd
      simp only [Via,hd.1,hd.2,true_and,List.length_cons]
      exact ⟨union (plus (h (i-d) (by omega))) ih.1, by omega⟩
    · rename_i hd
      have ne (k : Nat) : ¬Via p i d k := fun v => hd ⟨v.1,v.2.1⟩
      simp only [ne,false_or,List.length_cons]
      exact ⟨ih.1,by omega⟩

def build (edges : Edges) : Nat → Row × Nat
  | 0 => (#[some 0],3)
  | i+1 =>
    let r := build edges i
    let v := relax r.1 (i+1) (edges (i+1))
    (r.1.push v.1,r.2+v.2+6)

structure Law (edges : Edges) (p : Nat → Nat → Prop) : Prop where
  zero : p 0 0
  succ : ∀ i k, p (i+1) k ↔ ∃ d ∈ edges (i+1), Via p (i+1) d k

theorem built (edges : Edges) (p : Nat → Nat → Prop) (h : Law edges p)
    (n b : Nat) (hb : ∀ i, (edges i).length ≤ b) :
    let r := build edges n
    r.1.size = n+1 ∧ (∀ j ≤ n, Good (p j) (get r.1 j)) ∧ r.2 ≤ n*(12*b+8)+3 := by
  induction n with
  | zero =>
    refine ⟨rfl,?_,by simp [build]⟩
    intro j hj
    rw [show j = 0 by omega]
    exact ⟨h.zero,fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨len,inv,w⟩ := ih
    obtain ⟨g,v⟩ := relaxed p (build edges n).1 (n+1) (fun j hj => inv j (by omega)) (edges (n+1))
    have := hb (n+1)
    simp only [build,Array.size_push,len,Nat.succ_mul n]
    refine ⟨trivial,?_,by omega⟩
    intro j hj
    rw [get,Array.getElem?_push,len]
    split
    · subst j
      have e : p (n+1) = (fun k => ∃ d ∈ edges (n+1), Via p (n+1) d k) :=
        funext fun k => propext (h.succ n k)
      rw [e];exact g
    · exact inv j (by omega)

def solve (edges : Edges) (n : Nat) :=
  let r := build edges n
  (get r.1 n,r.2+3)
theorem solved (edges : Edges) (p : Nat → Nat → Prop) (h : Law edges p)
    (n b : Nat) (hb : ∀ i, (edges i).length ≤ b) :
    Good (p n) (solve edges n).1 ∧ (solve edges n).2 ≤ n*(12*b+8)+6 := by
  obtain ⟨_,g,w⟩ := built edges p h n b hb
  exact ⟨g n (by omega),by simp only [solve];omega⟩

def Pay (a : List Nat) (t k : Nat) :=
  ∃ s : List Nat, (∀ d ∈ s, d ∈ a) ∧ s.sum = t ∧ s.length = k

theorem coins (a : List Nat) (h : ∀ d ∈ a, 0 < d) : Law (fun _ => a) (Pay a) := by
  constructor
  · exact ⟨[],by simp⟩
  intro i k
  constructor
  · rintro ⟨s,hs,e,l⟩
    cases s with
    | nil => simp at e
    | cons d ds =>
      have hd := hs d (by simp)
      simp only [List.sum_cons] at e
      exact ⟨d,hd,h _ hd,by omega,ds.length,
        ⟨ds,fun x hx => hs _ (by simp [hx]),by omega,rfl⟩,l.symm⟩
  · rintro ⟨d,hd,_,le,j,⟨s,hs,e,l⟩,rfl⟩
    exact ⟨d::s,by simp [hd];exact hs,by simp;omega,by simp [l]⟩
end Hot100.Amount
namespace Hot100
open Amount

def P322.fast (a : List Nat) (n : Nat) :=
  let z := Amount.solve (fun _ => a) n
  (z.1.elim (-1 : Int) Int.ofNat,z.2+2)
theorem encodeGood (p : Nat → Prop) (r : Cell) (h : Good p r) :
    let y := r.elim (-1 : Int) Int.ofNat
    if y = -1 then ∀ k, ¬p k else ∃ k : Nat, y = (k:Int) ∧ p k ∧ ∀ j, p j → k ≤ j := by
  cases r with
  | none => exact h
  | some v =>
    change if (v:Int) = -1 then ∀ k, ¬p k else ∃ k : Nat, (v:Int) = k ∧ p k ∧ ∀ j, p j → k ≤ j
    split
    · omega
    exact ⟨v,rfl,h⟩

theorem P322.verified (a : List Nat) (n : Nat) (h : ∀ d ∈ a, 0 < d) :
    (if (P322.fast a n).1 = -1 then ∀ k, ¬Pay a n k else
      ∃ k : Nat, (P322.fast a n).1 = (k:Int) ∧ Pay a n k ∧ ∀ j, Pay a n j → k ≤ j) ∧
    (P322.fast a n).2 ≤ n*(12*a.length+8)+8 := by
  obtain ⟨g,w⟩ := solved _ _ (coins a h) n a.length (by simp)
  simp only [P322.fast]
  refine ⟨?_,by omega⟩
  exact encodeGood _ _ g
#guard (P322.fast [1,2,5] 11).1 == 3
#guard (P322.fast [2] 3).1 == -1
end Hot100
