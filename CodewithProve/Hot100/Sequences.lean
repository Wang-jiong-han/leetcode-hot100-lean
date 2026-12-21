import CodewithProve.Hot100.MergeRuns
namespace Hot100

def reverseInto (a acc : List Int) : List Int × Nat :=
  match a with
  | [] => (acc,2)
  | x::xs => let r := reverseInto xs (x::acc); (r.1,r.2+5)

theorem reverse_ok (a acc : List Int) :
    reverseInto a acc = (a.reverse ++ acc,5*a.length+2) := by
  induction a generalizing acc <;> simp_all [reverseInto] <;> omega

def P206.fast (a : List Int) := reverseInto a []
theorem P206.verified (a : List Int) : P206.fast a = (a.reverse,5*a.length+2) := by
  simp [fast,reverse_ok]

def sameList : List Int → List Int → Bool × Nat
  | [],[] => (true,3)
  | x::xs,y::ys =>
    if x == y then let r := sameList xs ys; (r.1,r.2+6) else (false,5)
  | _,_ => (false,3)

theorem same_ok (a b : List Int) :
    ((sameList a b).1 = true ↔ a = b) ∧ (sameList a b).2 ≤ 6*a.length+3 := by
  induction a generalizing b with
  | nil => cases b <;> simp [sameList]
  | cons x xs ih =>
    cases b with
    | nil => simp [sameList]
    | cons y ys =>
      have ⟨e,h⟩ := ih ys
      by_cases he : x = y <;> simp [sameList,he,e] <;> omega

def P234.fast (a : List Int) :=
  let v := reverseInto a []
  let z := sameList a v.1
  (z.1,v.2+z.2+2)
theorem P234.verified (a : List Int) :
    ((P234.fast a).1 = true ↔ a = a.reverse) ∧ (P234.fast a).2 ≤ 11*a.length+7 := by
  obtain ⟨e,h⟩ := same_ok a a.reverse
  simp [fast,reverse_ok,e]; omega

-- Copy exactly the first k elements in reverse order onto an accumulator.
def peel : List Int → Nat → List Int → (List Int × List Int) × Nat
  | a,0,r => ((r,a),2)
  | [],_+1,r => ((r,[]),3)
  | x::xs,k+1,r => let z := peel xs k (x::r); (z.1,z.2+6)

theorem peel_ok (a : List Int) (k : Nat) (r : List Int) (h : k ≤ a.length) :
    peel a k r = (((a.take k).reverse++r,a.drop k),6*k+2) := by
  induction k generalizing a r with
  | zero => simp [peel]
  | succ k ih =>
    cases a with
    | nil => simp at h
    | cons x xs => simp [peel,ih xs (x::r) (by simpa using h)];omega

-- Remaining count is maintained instead of rescanning every suffix.
def groupRev (k : Nat) (n : Nat) (a : List Int) : List Int × Nat :=
  if 0 < k ∧ k ≤ n then
    let v := peel a k []
    let z := groupRev k (n-k) v.1.2
    (v.1.1 ++ z.1,v.2+z.2+4*k+5)
  else (a,3)
termination_by n
decreasing_by omega

inductive Groups (k : Nat) : List Int → List Int → Prop where
  | last (s : List Int) : s.length < k → Groups k s s
  | full (u v r : List Int) : u.length = k → Groups k v r →
      Groups k (u++v) (u.reverse++r)

theorem group_ok (k : Nat) (hk : 0 < k) (a : List Int) (n : Nat) (h : n = a.length) :
    Groups k a (groupRev k n a).1 ∧ (groupRev k n a).2 ≤ 17*n+3 := by
  rw [groupRev]
  split
  · rename_i he
    have p := peel_ok a k [] (by omega)
    obtain ⟨e,b⟩ := group_ok k hk (a.drop k) (n-k) (by simp [h])
    simp only [p,List.append_nil]
    have g := Groups.full (a.take k) (a.drop k) _ (by simp;omega) e
    rw [List.take_append_drop] at g
    exact ⟨g,by omega⟩
  · exact ⟨.last a (by omega),by simp only;omega⟩
termination_by n
decreasing_by omega

def P25.fast (a : List Int) (k : Nat) :=
  let r := groupRev k a.length a
  (r.1,r.2+3*a.length+2)
theorem P25.verified (a : List Int) (k : Nat) (h : 0 < k) :
    Groups k a (P25.fast a k).1 ∧ (P25.fast a k).2 ≤ 20*a.length+5 := by
  obtain ⟨p,b⟩ := group_ok k h a _ rfl
  exact ⟨p,by simp only [fast];omega⟩

def P24.fast (a : List Int) := P25.fast a 2
theorem P24.verified (a : List Int) :
    Groups 2 a (P24.fast a).1 ∧ (P24.fast a).2 ≤ 20*a.length+5 :=
  P25.verified a 2 (by decide)

def P19.fast (a : List Int) (n : Nat) :=
  let k := a.length-n
  let v := peel a k []
  let z := reverseInto v.1.1 v.1.2.tail
  (z.1,v.2+z.2+3*a.length+5)
theorem P19.verified (a : List Int) (n : Nat) (h : 1 ≤ n) (hn : n ≤ a.length) :
    (P19.fast a n).1 = a.eraseIdx (a.length-n) ∧ (P19.fast a n).2 ≤ 14*a.length+9 ∧
    (P19.fast a n).1.length + 1 = a.length := by
  have hp := peel_ok a (a.length-n) [] (by omega)
  simp [fast,hp,reverse_ok,List.eraseIdx_eq_take_drop_succ]
  omega

-- Three reversals realize a right rotation. Time includes the initial
-- length scan and each reversed block, even when k is a multiple of n.
def P189.fast (a : List Int) (k : Nat) :=
  let r := reverseInto a []
  let v := peel r.1 (k%a.length) []
  let z := reverseInto v.1.2 []
  (v.1.1++z.1,r.2+v.2+z.2+7*a.length+5)
theorem P189.verified (a : List Int) (k : Nat) (ha : 0 < a.length) :
    (P189.fast a k).1 = a.drop (a.length-k%a.length) ++ a.take (a.length-k%a.length) ∧
    (P189.fast a k).2 ≤ 18*a.length+11 := by
  have h := Nat.mod_lt k ha
  have he := peel_ok a.reverse (k%a.length) [] (by simp;omega)
  simp [fast,reverse_ok,he,List.take_reverse,List.drop_reverse]
  omega

-- A running product goes down the stack and the suffix product comes
-- back up. No division, zeroes require no special case.
def products (p : Int) : List Int → List Int × Int × Nat
  | [] => ([],1,3)
  | x::xs =>
    let r := products (p*x) xs
    (p*r.2.1::r.1,x*r.2.1,r.2.2+9)

theorem products_ok (p : Int) (a : List Int) :
    (products p a).1.length = a.length ∧ (products p a).2.1 = a.prod ∧
    (products p a).2.2 = 9*a.length+3 ∧
    ∀ i < a.length, (products p a).1[i]? = some (p*(a.eraseIdx i).prod) := by
  induction a generalizing p with
  | nil => simp [products]
  | cons x xs ih =>
    obtain ⟨l,s,c,h⟩ := ih (p*x)
    simp only [products,List.length_cons,List.prod_cons,l,s,c]
    refine ⟨trivial,trivial,by omega,?_⟩
    intro i hi
    cases i with
    | zero => rfl
    | succ i => simp [h i (by omega),Int.mul_assoc]

def P238.fast (a : List Int) := products 1 a
theorem P238.verified (a : List Int) :
    (P238.fast a).1.length = a.length ∧ (P238.fast a).2.2 = 9*a.length+3 ∧
    ∀ i < a.length, (P238.fast a).1[i]? = some (a.eraseIdx i).prod := by
  obtain ⟨l,_,c,h⟩ := products_ok 1 a
  exact ⟨l,c,by simpa [fast] using h⟩

-- One comparison and one cons per element. The caller pays for concatenation.
def splitBy (p : Int → Bool) : List Int → List Int × List Int × Nat
  | [] => ([],[],2)
  | x::xs =>
    let r := splitBy p xs
    if p x then (x::r.1,r.2.1,r.2.2+6) else (r.1,x::r.2.1,r.2.2+6)

theorem split_ok (p : Int → Bool) (a : List Int) :
    splitBy p a = (a.filter p,a.filter (fun x => !p x),6*a.length+2) := by
  induction a with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [splitBy,h,ih] <;> omega

def P283.fast (a : List Int) :=
  let r := splitBy (· != 0) a
  (r.1 ++ r.2.1,r.2.2 + 4*r.1.length + 3)
theorem P283.verified (a : List Int) :
    (P283.fast a).1 = a.filter (· != 0) ++ List.replicate (a.count 0) 0 ∧
    (P283.fast a).1.Perm a ∧ (P283.fast a).2 ≤ 10*a.length+5 := by
  have e : a.filter (· == 0) = List.replicate (a.count 0) 0 := by
    apply List.eq_replicate_iff.mpr
    simp [List.count_eq_countP,List.countP_eq_length_filter]
  simp only [fast,split_ok]
  refine ⟨by simp [bne,e],List.filter_append_perm _ _,?_⟩
  have := List.length_filter_le (fun x : Int => x != 0) a
  omega

def P75.fast (a : List Int) :=
  let r := splitBy (· == 0) a
  let s := splitBy (· == 1) r.2.1
  (r.1 ++ (s.1 ++ s.2.1),r.2.2+s.2.2+4*(r.1.length+s.1.length)+6)
theorem P75.verified (a : List Int) (hc : ∀ x ∈ a, 0 ≤ x ∧ x ≤ 2) :
    (P75.fast a).1.Perm a ∧ (P75.fast a).1.Pairwise (· ≤ ·) ∧
    (P75.fast a).2 ≤ 16*a.length+10 := by
  let r := a.filter (fun x => !(x == 0))
  have e := List.filter_append_perm (fun x => x == 0) a
  have f := List.filter_append_perm (fun x => x == 1) r
  simp only [fast,split_ok]
  refine ⟨(f.append_left _).trans e,?_,?_⟩
  · have aux (u : List Int) (b : Int) (h : ∀ x ∈ u, x = b) : u.Pairwise (· ≤ ·) := by
      induction u with
      | nil => simp
      | cons x xs ih =>
        rw [List.pairwise_cons]
        exact ⟨fun y hy => by simp [h x (by simp), h y (by simp [hy])],
          ih (fun y hy => h y (by simp [hy]))⟩
    simp only [List.pairwise_append]
    refine ⟨aux _ 0 ?_,⟨aux _ 1 ?_,aux _ 2 ?_,?_⟩,?_⟩ <;>
      simp only [List.mem_filter,List.mem_append,beq_iff_eq] <;> grind
  · have el := e.length_eq
    have fl := f.length_eq
    simp only [r,List.length_append] at el fl
    omega

#guard (P75.fast [2,0,1,0]).1 == [0,0,1,2]
#guard (P24.fast [1,2,3]).1 == [2,1,3]
#guard (P25.fast [1,2,3,4,5] 3).1 == [3,2,1,4,5]
#guard (P19.fast [1,2,3] 3).1 == [2,3]
#guard (P189.fast [1,2,3] 4).1 == [3,1,2]
#guard (P238.fast [0,2,3]).1 == [6,0,0]
#guard (P283.fast [0,2,0,3]).1 == [2,3,0,0]
end Hot100
