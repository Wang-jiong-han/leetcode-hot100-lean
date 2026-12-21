import CodewithProve.Hot100.TreeOpt
namespace Hot100
abbrev Run := List Int
def leKey (a b : Int) := decide (a ≤ b)

def joinRuns : Run → Run → Run × Nat
  | [],ys => (ys,2)
  | x::xs,[] => (x::xs,3)
  | x::xs,y::ys =>
    if leKey x y then
      let a := joinRuns xs (y::ys)
      (x::a.1,a.2+8)
    else
      let a := joinRuns (x::xs) ys
      (y::a.1,a.2+8)

theorem joinSpec (a b : Run) :
    (joinRuns a b).1 = List.merge a b leKey ∧
    (joinRuns a b).2 ≤ 8*(a.length+b.length)+3 := by
  induction a,b using joinRuns.induct with
  | case1 => simp [joinRuns]
  | case2 => simp [joinRuns]
  | case3 x xs y ys h ih =>
    rw [joinRuns,List.merge]
    simp [h,ih.1]
    simp only [List.length_cons] at ih; omega
  | case4 x xs y ys h ih =>
    rw [joinRuns,List.merge]
    simp [h,ih.1]
    simp only [List.length_cons] at ih; omega

def P21.fast := joinRuns
theorem P21.verified (a b : Run) (ha : a.Pairwise (· ≤ ·)) (hb : b.Pairwise (· ≤ ·)) :
    Ordered (a++b) (P21.fast a b).1 ∧ (P21.fast a b).2 ≤ 8*(a.length+b.length)+3 := by
  obtain ⟨e,c⟩ := joinSpec a b
  refine ⟨?_,c⟩
  unfold fast
  rw [e]
  refine ⟨List.merge_perm_append _,?_⟩
  have h := List.pairwise_merge (le := leKey) (by simp [leKey];intros;omega)
    (by simp [leKey];intros;omega) a b (by simpa [leKey] using ha) (by simpa [leKey] using hb)
  simpa [leKey] using h

def pairRuns : List Run → List Run × Nat
  | [] => ([],2)
  | [a] => ([a],3)
  | a::b::rest =>
    let first := joinRuns a b
    let next := pairRuns rest
    (first.1::next.1,first.2+next.2+5)

def sortedRuns (l : List Run) := ∀ r ∈ l, r.Pairwise (· ≤ ·)
theorem pairSpec (l : List Run) (h : sortedRuns l) :
    sortedRuns (pairRuns l).1 ∧ (pairRuns l).1.flatten.Perm l.flatten ∧
    (pairRuns l).1.length = (l.length+1)/2 ∧
    (pairRuns l).2 ≤ 5*l.length+8*l.flatten.length+2 := by
  induction l using pairRuns.induct with
  | case1 => simp [pairRuns,sortedRuns]
  | case2 => simp [pairRuns,h]; omega
  | case3 a b rest ih =>
    obtain ⟨hd,hp,hl,hc⟩ := ih (fun r hr => h r (by simp [hr]))
    obtain ⟨⟨p,d⟩,c⟩ := P21.verified a b (h a (by simp)) (h b (by simp))
    rw [pairRuns]
    unfold P21.fast at p d c
    simp only [List.flatten_cons,List.length_append,List.length_cons]
    refine ⟨?_,?_,by omega,by omega⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact d
      · exact hd r hr
    · simpa [List.append_assoc] using p.append hp

def combine (l : List Run) : Run × Nat :=
  match l with
  | [] => ([],2)
  | [a] => (a,3)
  | a::b::xs =>
    let z := pairRuns (a::b::xs)
    let r := combine z.1
    (r.1,r.2+z.2+4)
termination_by l.length
decreasing_by
  have hl (s : List Run) : (pairRuns s).1.length ≤ s.length := by
    induction s using pairRuns.induct <;> simp [pairRuns] <;> omega
  simp [pairRuns]
  have := hl xs
  omega

theorem P23.verified (l : List Run) (h : sortedRuns l) (q : Nat) (hq : l.length ≤ 2^q) :
    Ordered l.flatten (combine l).1 ∧
    (combine l).2 ≤ 24*l.length + 8*l.flatten.length*q + 3 := by
  induction q generalizing l with
  | zero =>
    simp at hq
    match l with
    | [] => simp [combine,Ordered]
    | [a] => simp [combine,Ordered,h a (by simp)]
    | a::b::xs => simp at hq
  | succ q ih =>
    match l with
    | [] => simp [combine,Ordered]
    | [a] => simp [combine,Ordered,h a (by simp)]
    | a::b::xs =>
      rw [Nat.pow_succ] at hq
      obtain ⟨hd,hp,hl,hc⟩ := pairSpec _ h
      obtain ⟨⟨p,d⟩,cost⟩ := ih _ hd (by omega)
      rw [hp.length_eq] at cost
      rw [combine]
      refine ⟨⟨p.trans hp,d⟩,?_⟩
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at *
      omega

-- Bottom-up merge sort starts with one sorted singleton per element.
def P148.fast (a : Run) :=
  let r := combine (a.map (fun x => [x]))
  (r.1,r.2+4*a.length+2)
theorem P148.verified (a : Run) (q : Nat) (h : a.length ≤ 2^q) :
    Ordered a (P148.fast a).1 ∧ (P148.fast a).2 ≤ 28*a.length+8*a.length*q+5 := by
  have hd : sortedRuns (a.map fun x => [x]) := by simp [sortedRuns]
  have e : (a.map fun x => [x]).flatten = a := by clear h hd; induction a <;> simp_all
  obtain ⟨p,c⟩ := P23.verified _ hd q (by simpa)
  rw [e] at p
  rw [e,List.length_map] at c
  exact ⟨p,by simp only [P148.fast];omega⟩
#guard (combine [[1,4,9],[],[3,5],[2],[0]]).1 == [0,1,2,3,4,5,9]
#guard (P148.fast [3,2,4,1,-1]).1 == [-1,1,2,3,4]
end Hot100
