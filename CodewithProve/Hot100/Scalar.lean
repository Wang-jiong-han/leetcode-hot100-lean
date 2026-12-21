import CodewithProve.Hot100.Extracted
import CodewithProve.Hot100.Fast
namespace Hot100
open Py

theorem snocInd {P : List α → Prop} (xs : List α) (nil : P [])
    (push : ∀ l x, P l → P (l ++ [x])) : P xs := by
  suffices ∀ l : List α, P l.reverse by simpa using this xs.reverse
  intro l
  induction l with
  | nil => exact nil
  | cons x xs ih => rw [List.reverse_cons]; exact push _ _ ih

namespace P53
theorem mirror_segment (xs : List Int) (v : Int) : Segment xs v → Segment xs.reverse v := by
  rintro ⟨l,b,r,rfl,hb,rfl⟩
  exact ⟨r.reverse,b.reverse,l.reverse,by simp,by simpa using hb,by simp⟩

theorem forward (a : Int) (xs : List Int) :
    let s := xs.foldl code53.step (code53.start a).1
    let r := kadane (a::xs).reverse
    max s.1 0 = r.pref ∧ some s.2.1 = r.best := by
  induction xs using snocInd with
  | nil =>
    change max a 0 = max 0 (a+0) ∧ some a = some (max (a+0) (a+0))
    simp [Int.max_comm]
  | push l x ih =>
    let s := l.foldl code53.step (code53.start a).1
    change max s.1 0 = (kadane (a::l).reverse).pref ∧ some s.2.1 = _ at ih
    rw [← List.cons_append,List.reverse_append,List.foldl_append]
    change max (max s.1 0 + x) 0 = max 0 (x + (kadane (a::l).reverse).pref) ∧
      some (max (max s.1 0 + x) s.2.1) =
        some (max (x + (kadane (a::l).reverse).pref)
          ((kadane (a::l).reverse).best.getD (x + (kadane (a::l).reverse).pref)))
    rw [← ih.1,← ih.2,Option.getD_some]
    simp [Int.add_comm,Int.max_comm]

theorem source (a : Int) (xs : List Int) :
    IsMax (Segment (a::xs)) (code53.run a xs).1 ∧
    (code53.run a xs).2 ≤ xs.length*14+9 := by
  refine ⟨?_,code53.time ..⟩
  rw [Program.value]
  have h := kadane_correct (a::xs).reverse
  rw [← (forward a xs).2] at h
  obtain ⟨hm,hb⟩ := h
  exact ⟨by have e := mirror_segment _ _ hm; rw [List.reverse_reverse] at e; exact e,fun v hv => hb v (mirror_segment _ _ hv)⟩
#guard (code53.run (-3) [-4,-1,-5]).1 == -1
end P53

namespace P70
def ways : Nat → List (List Nat)
  | 0 => [[]]
  | 1 => [[1]]
  | n+2 => (ways (n+1)).map (1::·) ++ (ways n).map (2::·)

theorem twoStep {P : Nat → Prop} (n : Nat) (zero : P 0) (one : P 1)
    (more : ∀ i, P i → P (i+1) → P (i+2)) : P n := by
  suffices P n ∧ P (n+1) from this.1
  induction n with
  | zero => exact ⟨zero,one⟩
  | succ i ih => exact ⟨ih.2,more i ih.1 ih.2⟩

theorem exact_paths (n : Nat) : (ways n).Nodup ∧
    ∀ xs, xs ∈ ways n ↔ xs.sum = n ∧ ∀ d ∈ xs, d = 1 ∨ d = 2 := by
  induction n using twoStep with
  | zero =>
    refine ⟨by simp [ways],?_⟩
    intro xs
    cases xs <;> simp [ways] <;> omega
  | one =>
    refine ⟨by simp [ways],?_⟩
    intro xs
    cases xs with
    | nil => simp [ways]
    | cons d xs =>
      cases xs <;> simp [ways] <;> omega
  | more n h0 h1 =>
    rw [ways]
    constructor
    · rw [List.nodup_append]
      refine ⟨?_,?_,?_⟩
      · simpa [List.Nodup,List.pairwise_map] using h1.1
      · simpa [List.Nodup,List.pairwise_map] using h0.1
      · simp
    · intro xs
      cases xs <;> simp [h0.2,h1.2] <;> grind

theorem pair (n : Nat) :
    (List.replicate n (0 : Int)).foldl code70.step (code70.start 0).1 =
      (Int.ofNat (ways n).length, Int.ofNat (ways (n+1)).length, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ',List.foldl_append,ih]
    change (Int.ofNat (ways (n+1)).length,Int.ofNat (ways n).length + Int.ofNat (ways (n+1)).length, (0 : Int)) = _
    rw [ways.eq_3]
    simp [Nat.add_comm]

theorem source (n : Nat) :
    (code70.run 0 (List.replicate n 0)).1 = Int.ofNat (ways n).length ∧
    (code70.run 0 (List.replicate n 0)).2 ≤ n*10+9 := by
  constructor
  · rw [Program.value,pair]; rfl
  · have h := code70.time 0 (List.replicate n 0)
    rw [List.length_replicate] at h
    exact h
#guard (code70.run 0 (List.replicate 5 0)).1 == 8
end P70

namespace P136
def xor (v : BitVec 32) (x : Int) := v ^^^ BitVec.ofInt 32 x
theorem parity (xs ys : List Int) (hp : xs.Perm ys) (v : BitVec 32) :
    xs.foldl xor v = ys.foldl xor v := by
  induction hp generalizing v with
  | nil => rfl
  | cons a _ ih => exact ih _
  | swap x y xs =>
    simp only [List.foldl_cons, xor, BitVec.xor_assoc]
    rw [BitVec.xor_comm (BitVec.ofInt 32 y)]
  | trans _ _ h g => exact (h _).trans (g _)

theorem cancel (xs : List Int) (v : BitVec 32) :
    (xs.flatMap fun x => [x,x]).foldl xor v = v := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.foldl_cons,xor,
      BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
    exact ih

theorem bridge (xs : List Int) (v : BitVec 32) :
    (xs.foldl code136.step (v.toInt,0,0)).1 = (xs.foldl xor v).toInt := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih =>
    change (xs.foldl code136.step ((BitVec.ofInt 32 v.toInt ^^^ BitVec.ofInt 32 x).toInt,0,0)).1 = _
    rw [BitVec.ofInt_toInt]
    exact ih _

theorem source (xs pairs : List Int) (u : Int)
    (hp : xs.Perm (u :: pairs.flatMap fun x => [x,x]))
    (lo : -(2^31) ≤ u) (hi : u < 2^31) :
    (code136.run 0 xs).1 = u ∧ (code136.run 0 xs).2 ≤ xs.length*8+7 := by
  refine ⟨?_,code136.time ..⟩
  rw [Program.value]
  change (xs.foldl code136.step ((0#32).toInt,0,0)).1 = u
  rw [bridge,parity _ _ hp,List.foldl_cons,cancel,xor,BitVec.zero_xor]
  exact BitVec.toInt_ofInt_eq_self (by decide) lo hi
#guard (code136.run 0 [2,-9,2]).1 == -9
end P136

namespace P169
def excess (xs : List Int) (v : Int) : Int := 2*(xs.count v : Int)-xs.length
theorem invariant (xs : List Int) (v : Int) :
    let s := xs.foldl code169.step (code169.start 0).1
    0 ≤ s.1 ∧ excess xs v ≤ if v = s.2.1 then s.1 else -s.1 := by
  induction xs using snocInd with
  | nil => simp [excess,Program.start,code169,block,Cmd.exec,E.eval,Py.set]
  | push l x ih =>
    let s := l.foldl code169.step (code169.start 0).1
    change 0 ≤ s.1 ∧ excess l v ≤ (if v = s.2.1 then s.1 else -s.1) at ih
    rw [List.foldl_append]
    have eq : excess (l++[x]) v = excess l v + (if x = v then 1 else -1) := by
      by_cases e : x = v <;> simp [excess,List.count_append,e] <;> omega
    rw [eq]
    change let c := if s.1 = 0 then x else s.2.1
           let k := s.1 + (if x = c then 1 else -1)
           0 ≤ k ∧ excess l v + (if x = v then 1 else -1) ≤ if v = c then k else -k
    grind

theorem source (xs : List Int) (v : Int) (h : xs.length < 2*xs.count v) :
    (code169.run 0 xs).1 = v ∧ (code169.run 0 xs).2 ≤ xs.length*20+7 := by
  constructor
  · rw [Program.value]
    have hx := invariant xs v
    simp only [excess] at hx
    change (xs.foldl code169.step (code169.start 0).1).2.1 = v
    split at hx <;> omega
  · exact Nat.le_trans (code169.time ..) (by
      change xs.length * 18 + 7 ≤ _
      omega)
#guard (code169.run 0 [1,2,1]).1 == 1
end P169
end Hot100
