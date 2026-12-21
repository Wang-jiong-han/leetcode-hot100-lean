import CodewithProve.Hot100.Slices
namespace Hot100
open Slices
namespace P5
def palindrome (s : Text) := s = s.reverse
def update (x : Char) (s : Text) (r : Flags) : Flags :=
  true::true::List.zipWith (fun y b => (x == y) && b) s r

theorem borders (x y : Char) (p : Text) :
    palindrome (x::(p++[y])) ↔ x = y ∧ palindrome p := by
  simp [palindrome]
  grind

theorem nextRow (x : Char) (s : Text) (r : Flags) (h : Row palindrome s r) :
    Row palindrome (x::s) (update x s r) := by
  refine ⟨by simp [update,h.1],?_⟩
  intro i hi
  cases i with
  | zero => simp [update,palindrome]
  | succ i =>
    cases i with
    | zero => simp [update,palindrome]
    | succ i =>
      rw [List.length_cons] at hi
      have l : i < s.length := by omega
      have d : i < r.length := by rw [h.1];omega
      rw [update,List.getElem?_cons_succ,List.getElem?_cons_succ,List.getElem?_zipWith,
        List.getElem?_eq_getElem l,List.getElem?_eq_getElem d,List.take_succ_cons,List.take_add_one,
        List.getElem?_eq_getElem l]
      have b := h.2 i (by omega)
      rw [List.getElem?_eq_getElem d] at b
      simp at b
      change some ((x == s[i]) && r[i]) = some true ↔ palindrome (x::(s.take i ++ [s[i]]))
      rw [borders];simp [b]
def fast := Slices.search update
theorem verified (s : Text) :
    Slices.Best palindrome s (fast s) ∧ (fast s).time = 25*(s.length*(s.length+1))+3 :=
  (search_ok palindrome rfl update nextRow s).2
#guard (fast "cbbd".toList).word == "bb".toList
end P5

namespace P32
-- Run the grammar recognizer once for all prefixes of a given suffix.
def prefixes (z : Option (List Char)) : Text → Flags
  | [] => [z == some []]
  | x::xs => (z == some [])::prefixes (P20.step z x) xs
theorem flags (z : Option (List Char)) (s : Text) :
    (prefixes z s).length = s.length+1 ∧
    ∀ i ≤ s.length, (prefixes z s)[i]? = some true ↔
      (drive P20.step z (s.take i)).1 = some [] := by
  induction s generalizing z with
  | nil => simp [prefixes,drive]
  | cons x xs ih =>
    obtain ⟨l,e⟩ := ih (P20.step z x)
    refine ⟨by simp [prefixes,l],?_⟩
    intro i hi
    cases i with
    | zero => simp [prefixes,drive]
    | succ i =>
      rw [List.length_cons] at hi
      simpa [prefixes,drive] using e i (by omega)
def update (x : Char) (s : Text) (_ : Flags) := prefixes (some []) (x::s)
theorem nextRow (x : Char) (s : Text) (r : Flags) (_ : Row P20.Valid s r) :
    Row P20.Valid (x::s) (update x s r) := by
  obtain ⟨l,e⟩ := flags (some []) (x::s)
  refine ⟨l,?_⟩
  intro i hi
  rw [← P20.grammar];simpa [update,P20.answer,P20.run] using e i hi
def fast := Slices.search update
theorem verified (s : Text) :
    Slices.Best P20.Valid s (fast s) ∧ (fast s).time = 25*(s.length*(s.length+1))+3 :=
  (search_ok _ .nil update nextRow s).2
#guard (fast ")()())".toList).len == 4
end P32
end Hot100
