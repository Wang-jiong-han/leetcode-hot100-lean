import CodewithProve.Hot100.CentralRank
namespace Hot100.P295
open P46
-- A permutation lists the original positions from smallest to largest.
-- Input values are ranks. Sentinel positions use -1 or an index outside
-- the permutation. One comparison-tree leaf chooses n output positions.
def pos (n : Nat) := (List.range n).map (fun x : Nat => (x : Int))
def rankKey (p : List Int) (j : Int) : Int := if j < 0 then -1 else (p.idxOf j : Int)
def snapshot (n : Nat) (p : List Int) (i : Nat) :=
  List.replicate (n-1) (-1) ++ (pos n).map (rankKey p) ++ List.replicate (2*i) ((n : Int))
theorem positions (n : Nat) : (pos n).length = n ∧ (pos n).Nodup := by
  refine ⟨by simp [pos],?_⟩
  unfold pos;rw [List.Nodup,List.pairwise_map]
  exact List.nodup_range.imp (fun h e => h (by omega))

theorem keys {p n} (h : p.Perm (pos n)) : ((pos n).map (rankKey p)).Perm (pos n) := by
  have d := h.symm.nodup (positions _).2
  have e : p.map (rankKey p) = pos n := by
    apply List.ext_getElem (by simp [h.length_eq])
    intro i a b
    have hi : i < p.length := by simpa using a
    have nonneg : 0 ≤ p[i] := by
      obtain ⟨x,_,m⟩ := List.mem_map.mp (h.mem_iff.mp (List.getElem_mem hi));omega
    simp only [pos,List.getElem_map,List.getElem_range,rankKey,ite_eq_right (Int.not_lt.mpr nonneg),
      d.idxOf_getElem]
  exact e ▸ h.symm.map (rankKey p)

theorem next_rank {n p i y} (h : p.Perm (pos n)) (hi : i < n)
    (ans : Answer (snapshot n p i) y) : y = (i : Int) + (i : Int) := by
  let left := List.replicate (n-1) (-1 : Int) ++ pos i
  let right := ((List.range (n-(i+1))).map fun x => ((i+1+x : Nat) : Int)) ++
    List.replicate (2*i) ((n : Int))
  have mid : pos n = pos i ++ (i : Int) ::
      ((List.range (n-(i+1))).map fun x => ((i+1+x : Nat) : Int)) := by
    have e : List.range n = List.range (i+1) ++ (List.range (n-(i+1))).map (i+1+·) := by
      rw [← List.range_add,show i+1+(n-(i+1)) = n by omega]
    simp [pos,e,List.range_succ,Function.comp_def]
  have q : (snapshot n p i).Perm (left++(i : Int)::right) := by
    unfold snapshot
    apply List.Perm.trans (((keys h).append_left _).append_right _)
    rw [mid];simp [left,right]
  apply odd_rank q _ _ _ ans
  · simp [left,right,pos];omega
  · intro t m
    simp [left,pos] at m
    rcases m with ⟨_,rfl⟩|⟨x,hx,rfl⟩ <;> omega
  · intro t m
    simp [right] at m
    rcases m with ⟨x,_,rfl⟩|⟨_,rfl⟩ <;> omega

-- n real keys, n-1 low sentinels, and two high sentinels between
-- successive queries. All queries have odd population. The result
-- bounds total comparisons, with no restriction on which operation pays.
def CorrectSelections (n : Nat) (p output : List Int) :=
  output.length = n ∧ ∀ i (hi : i < output.length),
    Answer (snapshot n p i) (rankKey p output[i] + rankKey p output[i])

theorem identify {n p output} (h : p.Perm (pos n)) (e : CorrectSelections n p output) :
    output = p := by
  have l := h.length_eq.trans (positions n).1
  apply List.ext_getElem (e.1.trans l.symm)
  intro i hi ip
  have eq := next_rank h (show i < n by omega) (e.2 i hi)
  unfold rankKey at eq
  split at eq
  · omega
  · have d : p.idxOf output[i] = i := by omega
    have u := List.getElem_idxOf (show p.idxOf output[i] < p.length by omega)
    simpa [d] using u.symm

theorem comparisons {n q : Nat} (t : Binary (List Int) (List Int) q)
    (ok : ∀ p, p.Perm (pos n) → CorrectSelections n p (t.eval p)) :
    fact n ≤ 2^q := by
  obtain ⟨l,d⟩ := positions n
  obtain ⟨nd,mem⟩ := gen_correct n _ l d
  have sub : gen n (pos n) ⊆ t.leaves := by
    intro p hp
    have m := (mem p).mp hp
    exact identify m (ok p m) ▸ t.reachable p
  rw [← gen_size n _ l]
  exact Nat.le_trans (nd.length_le_of_subset sub) t.capacity

theorem batch_lower {k q : Nat} (hk : 1 ≤ k) (t : Binary (List Int) (List Int) q)
    (ok : ∀ p, p.Perm (pos (k+k)) → CorrectSelections (k+k) p (t.eval p)) :
    k * k.log2 ≤ q := by
  have tail (i : Nat) : k^i ≤ fact (k+i) := by
    induction i with
    | zero => have := fact_pos k;rw [Nat.pow_zero,Nat.add_zero];omega
    | succ i ih =>
      rw [Nat.pow_succ,Nat.mul_comm,Nat.add_succ,fact]
      exact Nat.mul_le_mul (by omega) ih
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.mul_comm k,Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _)
    (Nat.le_trans (tail k) (comparisons t ok))
end Hot100.P295
