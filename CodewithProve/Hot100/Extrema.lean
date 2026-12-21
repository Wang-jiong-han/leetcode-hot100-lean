import CodewithProve.Hot100.Scalar
namespace Hot100
open Py

namespace P198
-- A legal plan records whether the last house was robbed.
inductive Plan : List Int → Bool → Int → Prop where
  | empty : Plan [] false 0
  | pass {xs b v} (x : Int) : Plan xs b v → Plan (xs++[x]) false v
  | take {xs v} (x : Int) : Plan xs false v → Plan (xs++[x]) true (v+x)

def Legal (xs : List Int) (n : Int) := ∃ b, Plan xs b n

theorem plan_last (xs : List Int) (x : Int) (b : Bool) (v : Int) :
    Plan (xs++[x]) b v → ((b = false ∧ Legal xs v) ∨
      (b = true ∧ ∃ u, Plan xs false u ∧ v = u+x)) := by
  generalize he : xs++[x] = ys
  intro h
  cases h with
  | empty => simp at he
  | pass y h =>
    simp at he
    obtain ⟨rfl,rfl⟩ := he
    exact .inl ⟨rfl,_,h⟩
  | take y h =>
    simp at he
    obtain ⟨rfl,rfl⟩ := he
    exact .inr ⟨rfl,_,h,rfl⟩

theorem optimum (xs : List Int) :
    let s := xs.foldl code198.step (code198.start 0).1
    P53.IsMax (Plan xs false) s.1 ∧ P53.IsMax (Legal xs) s.2.1 := by
  induction xs using snocInd with
  | nil =>
    have h (b v) (p : Plan [] b v) : v = 0 := by
      generalize he : ([] : List Int) = a at p
      cases p <;> simp_all
    exact ⟨⟨.empty,fun v hv => Int.le_of_eq (h _ _ hv)⟩,⟨⟨false,.empty⟩,
      fun v ⟨_,hv⟩ => Int.le_of_eq (h _ _ hv)⟩⟩
  | push l x ih =>
    let s := l.foldl code198.step (code198.start 0).1
    change P53.IsMax (Plan l false) s.1 ∧ P53.IsMax (Legal l) s.2.1 at ih
    obtain ⟨⟨h1,u1⟩,⟨⟨b,h2⟩,u2⟩⟩ := ih
    rw [List.foldl_append]
    change P53.IsMax (Plan (l++[x]) false) s.2.1 ∧ P53.IsMax (Legal (l++[x])) (max s.2.1 (s.1+x))
    refine ⟨⟨.pass _ h2,?_⟩,⟨?_,?_⟩⟩
    · intro v hv
      rcases plan_last l x _ _ hv with ⟨_,h⟩|⟨h,_⟩
      · exact u2 v h
      · contradiction
    · by_cases h : s.1+x ≤ s.2.1
      · rw [Int.max_eq_left h]; exact ⟨_,.pass _ h2⟩
      · rw [Int.max_eq_right (by omega)]; exact ⟨_,.take _ h1⟩
    · rintro v ⟨a,h⟩
      rcases plan_last l x a v h with ⟨_,h⟩|⟨_,u,hu,rfl⟩
      · have := u2 _ h; omega
      · have := u1 _ hu; omega

theorem source (xs : List Int) : P53.IsMax (Legal xs) (code198.run 0 xs).1 ∧
    (code198.run 0 xs).2 ≤ xs.length*12+9 := by
  rw [Program.value]
  exact ⟨(optimum xs).2,code198.time ..⟩
#guard (code198.run 0 [2,7,9,3,1]).1 == 12
end P198

namespace P121
def Trade (xs : List Int) (v : Int) := v = 0 ∨
  ∃ l r : List Int, ∃ price ∈ l, ∃ sale : Int, xs = l ++ sale::r ∧ v = sale-price

theorem trade_last (xs : List Int) (x v : Int) :
    Trade (xs++[x]) v ↔ Trade xs v ∨ ∃ p ∈ xs, v = x-p := by
  constructor
  · rintro (rfl|⟨l,r,p,hp,s,e,rfl⟩)
    · exact .inl (.inl rfl)
    induction r using snocInd with
    | nil =>
      simp at e
      obtain ⟨rfl,rfl⟩ := e
      exact .inr ⟨_,hp,rfl⟩
    | push a y _ =>
      rw [← List.cons_append,← List.append_assoc] at e

      have := congrArg List.reverse e
      simp at this
      exact .inl (.inr ⟨l,a,p,hp,s,by grind,rfl⟩)
  · rintro ((rfl|⟨l,r,p,hp,s,rfl,rfl⟩)|⟨p,hp,rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨l,r++[x],p,hp,s,by simp,rfl⟩
    · exact .inr ⟨xs,[],p,hp,x,rfl,rfl⟩

-- Any initial sentinel at least the first price simulates +infinity.
theorem invariant (a cap : Int) (ha : a ≤ cap) (xs : List Int) :
    let s := (a::xs).foldl code121.step (code121.start cap).1
    s.1 ∈ a::xs ∧ (∀ y ∈ a::xs, s.1 ≤ y) ∧ P53.IsMax (Trade (a::xs)) s.2.1 := by
  induction xs using snocInd with
  | nil =>
    change min a cap ∈ [a] ∧ (∀ y ∈ [a], min a cap ≤ y) ∧
      P53.IsMax (Trade [a]) (max 0 (a-min a cap))
    rw [Int.min_eq_left ha]
    simp [P53.IsMax,Trade]
    rintro w l r p hp sale e
    have := congrArg List.length e
    have := List.length_pos_of_mem hp
    simp at *
    omega
  | push l x ih =>
    let s := (a::l).foldl code121.step (code121.start cap).1
    change s.1 ∈ a::l ∧ (∀ y ∈ a::l, s.1 ≤ y) ∧ P53.IsMax (Trade (a::l)) s.2.1 at ih
    obtain ⟨hm,hl,ht,hu⟩ := ih
    have hz := hu 0 (.inl rfl)
    rw [← List.cons_append,List.foldl_append]
    change min x s.1 ∈ (a::l)++[x] ∧ (∀ y ∈ (a::l)++[x], min x s.1 ≤ y) ∧
      P53.IsMax (Trade ((a::l)++[x])) (max s.2.1 (x-min x s.1))
    refine ⟨?_,?_,?_,?_⟩
    · rw [List.mem_append]; by_cases h : x ≤ s.1
      · simp [Int.min_eq_left h]
      · rw [Int.min_eq_right (by omega)]; exact .inl hm
    · intro y hy
      rcases List.mem_append.mp hy with h|h
      · have := hl _ h; omega
      · simp at h; omega
    · rw [trade_last]
      by_cases h : x-min x s.1 ≤ s.2.1
      · rw [Int.max_eq_left h]; exact .inl ht
      · exact .inr ⟨_,hm,by omega⟩
    · intro v hv
      rcases (trade_last ..).mp hv with h|⟨p,hp,rfl⟩
      · have := hu _ h; omega
      · have := hl _ hp; omega

theorem source (a cap : Int) (ha : a ≤ cap) (xs : List Int) :
    P53.IsMax (Trade (a::xs)) (code121.run cap (a::xs)).1 ∧
    (code121.run cap (a::xs)).2 ≤ (xs.length+1)*14+9 := by
  rw [Program.value]
  exact ⟨(invariant a cap ha xs).2.2,code121.time ..⟩
#guard (code121.run 7 [7,1,5,3,6,4]).1 == 5
end P121
end Hot100
