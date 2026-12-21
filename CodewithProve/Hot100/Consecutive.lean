import CodewithProve.Hot100.Frequency
namespace Hot100.P128

def Chain (a : List Int) (x : Int) (k : Nat) := ∀ i : Nat, i < k → x+i ∈ a
def segment (x : Int) (k : Nat) := (List.range k).map (fun i : Nat => x+i)
theorem mem (y x : Int) (k : Nat) : y ∈ segment x k ↔ x ≤ y ∧ y < x+k := by
  simp only [segment,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,h,e⟩;omega
  · intro h;exact ⟨(y-x).toNat,by omega,by omega⟩
theorem single (x : Int) (k : Nat) : (segment x k).Nodup := by
  rw [segment,List.Nodup,List.pairwise_map]
  exact List.pairwise_lt_range.imp (by intros;omega)
theorem sub {a : List Int} {x : Int} {k : Nat} (c : Chain a x k) : segment x k ⊆ a := by
  intro v hv
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp hv
  exact c i (List.mem_range.mp h)
theorem limited {a : List Int} {x : Int} {k : Nat} (c : Chain a x k) : k ≤ a.length := by
  simpa [segment] using (single x k).length_le_of_subset (sub c)

def climb (m : Counts) (x : Int) : Nat → Nat
  | 0 => 0
  | n+1 => if freq m x = 0 then 0 else climb m (x+1) n+1

theorem climbed (a : List Int) (m : Counts) (hm : ∀ x, freq m x = 0 ↔ x ∉ a)
    (x : Int) (n : Nat) :
    Chain a x (climb m x n) ∧ ∀ k ≤ n, Chain a x k → k ≤ climb m x n := by
  induction n generalizing x with
  | zero => simp [climb,Chain]
  | succ n ih =>
    rw [climb]
    split
    · rename_i e
      have ne := (hm x).mp e
      exact ⟨by simp [Chain],fun k _ h => by
        by_cases z : k = 0
        · omega
        · exact False.elim (ne (by simpa using h 0 (by omega)))⟩
    · rename_i e
      have hx : x ∈ a := by rw [hm] at e;exact Classical.byContradiction e
      obtain ⟨c,b⟩ := ih (x+1)
      constructor
      · intro i hi
        cases i with
        | zero => simpa
        | succ i => simpa [Int.add_assoc,Int.add_comm (1:Int)] using c i (by omega)
      · intro k hk h
        have := b (k-1) (by omega) (by
          intro i hi
          rw [show x+1+(i:Int) = x+((i+1:Nat):Int) by omega];exact h _ (by omega))
        omega

def starts (m : Counts) (keys : List Int) := keys.filter fun x => freq m (x-1) == 0
def maxRun (m : Counts) (n : Nat) : List Int → Nat × Nat
  | [] => (0,2)
  | x::xs =>
    let k := climb m x n
    let r := maxRun m n xs
    (max k r.1,r.2+10*k+12)

theorem aggregate (m : Counts) (n : Nat) (s : List Int) :
    let z := maxRun m n s
    (∃ x, z.1 = 0 ∨ (x ∈ s ∧ z.1 = climb m x n)) ∧
    (∀ x ∈ s, climb m x n ≤ z.1) ∧
    z.2 = 10*(s.flatMap fun x => segment x (climb m x n)).length+12*s.length+2 := by
  induction s with
  | nil => simp [maxRun]
  | cons x xs ih =>
    obtain ⟨⟨y,h⟩,b,w⟩ := ih
    simp only [maxRun,List.mem_cons,List.flatMap_cons,List.length_append,List.length_cons,
      show ∀ v k, (segment v k).length = k by simp [segment]]
    refine ⟨?_,by grind,by omega⟩
    rw [Nat.max_def];split
    · exact ⟨y,by grind⟩
    · exact ⟨x,by simp⟩

theorem extendLeft (a : List Int) (x : Int) (k : Nat) (hk : 0 < k) (h : Chain a x k) :
    ∃ y j, y ∈ a ∧ y-1 ∉ a ∧ k ≤ j ∧ Chain a y j := by
  by_cases he : x-1 ∈ a
  · have step : Chain a (x-1) (k+1) := by
      intro i hi
      cases i with
      | zero => simpa
      | succ i =>
        rw [show x-1+((i+1:Nat):Int) = x+i by omega]
        exact h i (by omega)
    obtain ⟨y,j,m,n,l,c⟩ := extendLeft a _ _ (by omega) step
    exact ⟨y,j,m,n,by omega,c⟩
  · exact ⟨x,k,by simpa using h 0 hk,he,by omega,h⟩
termination_by a.length-k
decreasing_by have := limited step;omega

def fast (a : List Int) :=
  let r := P347.histogram a
  let z := maxRun r.1 a.length (starts r.1 r.2.1)
  (z.1,z.2+r.2.2+12*a.length+4)

theorem verified (a : List Int) :
    (∃ x, Chain a x (fast a).1) ∧ (∀ x k, Chain a x k → k ≤ (fast a).1) ∧
    (fast a).2 ≤ 46*a.length+9 := by
  obtain ⟨e,d,b,l,c⟩ := P347.counts a
  let m := (P347.histogram a).1
  let s := starts m (P347.histogram a).2.1
  have hm (x : Int) : freq m x = 0 ↔ x ∉ a := by rw [e,List.count_eq_zero]
  have hs (x : Int) : x ∈ s ↔ x ∈ a ∧ x-1 ∉ a := by simp [s,starts,hm,b]
  have ds : s.Nodup := d.filter _
  have cl (x : Int) := climbed a m hm x a.length
  let f := fun x => segment x (climb m x a.length)
  have nd : (s.flatMap f).Nodup := by
    rw [List.Nodup,List.pairwise_flatMap]
    refine ⟨fun x _ => single ..,?_⟩
    apply List.Pairwise.imp_of_mem _ ds
    intro x y hx hy ne u hu v hv eq
    have nx := ((hs x).mp hx).2
    have ny := ((hs y).mp hy).2
    rw [show f x = _ from rfl,mem] at hu
    rw [show f y = _ from rfl,mem] at hv
    by_cases he : x < y
    · exact ny (sub (cl x).1 ((mem ..).mpr (by omega)))
    · exact nx (sub (cl y).1 ((mem ..).mpr (by omega)))
  have total := nd.length_le_of_subset (l₂:=a) (by
    intro v hv;obtain ⟨x,_,h⟩ := List.mem_flatMap.mp hv;exact sub (cl x).1 h)
  have ls : s.length ≤ a.length := Nat.le_trans (List.length_filter_le ..) l
  obtain ⟨⟨x,p⟩,u,w⟩ := aggregate m a.length s
  change (∃ x, Chain a x (maxRun m a.length s).1) ∧
    (∀ x k, Chain a x k → k ≤ (maxRun m a.length s).1) ∧
    (maxRun m a.length s).2+(P347.histogram a).2.2+12*a.length+4 ≤ _
  refine ⟨⟨x,?_⟩,?_,by unfold f at total;omega⟩
  · rcases p with h|⟨_,h⟩
    · simp [h,Chain]
    · rw [h];exact (cl x).1
  · intro v k h
    by_cases hk : k = 0
    · omega
    obtain ⟨y,j,hy,ne,le,ch⟩ := extendLeft a v k (by omega) h
    exact Nat.le_trans le (Nat.le_trans ((cl y).2 j (limited ch) ch) (u _ ((hs y).mpr ⟨hy,ne⟩)))
#guard (fast [100,4,200,1,3,2,2]).1 == 4
end Hot100.P128
