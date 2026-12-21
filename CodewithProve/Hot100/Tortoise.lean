import CodewithProve.Hot100.Orbit
namespace Hot100
namespace Floyd
-- n is a bound on the number of reachable states, counting null if
-- present. Fuel exhaustion is proved unreachable on the stated inputs.
def chase (c : Chain) (slow fast : Nat) : Nat → Nat × Nat
  | 0 => (slow,2)
  | f+1 =>
    let s := c.next slow
    let t := c.next (c.next fast)
    if s = t then (s,8) else
      let r := chase c s t f
      (r.1,r.2+8)
def sync (c : Chain) (x y : Nat) : Nat → Nat × Nat
  | 0 => (x,2)
  | f+1 =>
    if x = y then (x,3) else
      let r := sync c (c.next x) (c.next y) f
      (r.1,r.2+6)
def detect (c : Chain) (n : Nat) :=
  let r := chase c c.first c.first n
  let s := sync c c.first r.1 n
  (s.1,r.2+s.2+3)

theorem hit (c : Chain) (k : Nat) (hk : path c k = path c (k+k)) (i f : Nat)
    (lo : i < k) (hi : k ≤ i+f) :
    let r := chase c (path c i) (path c (i+i)) f
    (∃ j, 0 < j ∧ path c j = path c (j+j) ∧ r.1 = path c j) ∧ r.2 ≤ 8*f := by
  induction f generalizing i with
  | zero => omega
  | succ f ih =>
    rw [chase]
    have step : c.next (c.next (path c (i+i))) = path c (i+1+(i+1)) := by
      rw [show i+1+(i+1) = i+i+1+1 by omega];rfl
    simp only [step,show c.next (path c i) = path c (i+1) from rfl]
    split
    · rename_i e
      exact ⟨⟨i+1,by omega,e,rfl⟩,by simp only; omega⟩
    · rename_i e
      have ne : i+1 ≠ k := by intro he;subst k; contradiction
      obtain ⟨⟨j,hj,w,v⟩,b⟩ := ih (i+1) (by omega) (by omega)
      exact ⟨⟨j,hj,w,v⟩,by simp only;omega⟩

theorem align {c : Chain} {m p : Nat} (h : Loop c m p) (k : Nat) (hk : 0 < k)
    (e : path c k = path c (k+k)) (i f : Nat) (lo : i ≤ m) (hi : m < i+f) :
    sync c (path c i) (path c (k+i)) f = (path c m,6*(m-i)+3) := by
  induction f generalizing i with
  | zero => omega
  | succ f ih =>
    rw [sync]
    by_cases he : i = m
    · subst i; rw [ite_eq_left (h.reset k hk e)];simp
    · rw [ite_eq_right (h.before i (k+i) (by omega) (by omega))]
      have z := ih (i+1) (by omega) (by omega)
      rw [show k+(i+1) = k+i+1 by omega] at z
      simp only [path] at z
      simp only [z]
      congr 1;omega

theorem detects {c : Chain} {m p : Nat} (h : Loop c m p) (n : Nat) (bound : m+p ≤ n) :
    (detect c n).1 = path c m ∧ (detect c n).2 ≤ 14*n+6 := by
  obtain ⟨k,hk,w,e⟩ := h.meet
  obtain ⟨⟨j,hj,z,r⟩,b⟩ := hit c k e 0 n hk (by omega)
  have hp := h.positive
  have y := align h j hj z 0 n (by omega) (by omega)
  simp only [Nat.add_zero,path] at r b y
  simp only [detect,r,y]
  exact ⟨trivial,by omega⟩

def Cyclic (c : Chain) := ∃ i j, i < j ∧ path c i ≠ 0 ∧ path c i = path c j
def Entry (c : Chain) (v : Nat) :=
  ∃ i j, i < j ∧ path c i = v ∧ path c i = path c j ∧
    ∀ u < i, ∀ w > u, path c u ≠ path c w
theorem null_tail (c : Chain) (h0 : c.next 0 = 0) (i j : Nat) (e : path c i = 0) (h : i ≤ j) :
    path c j = 0 := by
  induction j with
  | zero => rw [show i = 0 by omega] at e;exact e
  | succ j ih =>
    by_cases eq : i = j+1
    · rwa [← eq]
    · rw [path,ih (by omega),h0]
end Floyd
open Floyd

-- Node ID 0 is null and remains null. Supplied capacity n includes it.
theorem P142.verified (c : Chain) (n : Nat) (h0 : c.next 0 = 0)
    (bound : ∀ j, path c j < n) :
    (if (detect c n).1 = 0 then ¬ Cyclic c else Entry c (detect c n).1) ∧
    ((detect c n).1 ≠ 0 ↔ Cyclic c) ∧ (detect c n).2 ≤ 14*n+6 := by
  obtain ⟨m,p,b,h⟩ := Floyd.finite c n bound
  obtain ⟨e,w⟩ := detects h n b
  have hp := h.positive
  have iff : path c m ≠ 0 ↔ Cyclic c := by
    constructor
    · exact fun ne => ⟨m,m+p,by omega,ne,h.closes⟩
    · rintro ⟨i,j,lt,ne,eq⟩ hz
      by_cases hi : i < m
      · exact h.before i j hi lt eq
      · exact ne (null_tail c h0 m i hz (by omega))
  rw [e]
  refine ⟨?_,iff,w⟩
  split
  · exact fun h => (iff.mpr h) (by assumption)
  · exact ⟨m,m+p,by omega,rfl,h.closes,fun u hu v hv => h.before u v hu hv⟩

def P141.fast (c : Chain) (n : Nat) := ((detect c n).1 != 0,(detect c n).2+1)
theorem P141.verified (c : Chain) (n : Nat) (h0 : c.next 0 = 0)
    (bound : ∀ j, path c j < n) :
    ((P141.fast c n).1 = true ↔ Cyclic c) ∧ (P141.fast c n).2 ≤ 14*n+7 := by
  obtain ⟨_,e,w⟩ := P142.verified c n h0 bound
  simp [P141.fast,e];omega
#guard (detect ⟨1,fun x => #[0,2,3,4,2][x]?.getD 0⟩ 5).1 == 2
#guard (detect ⟨1,fun x => #[0,2,3,0][x]?.getD 0⟩ 4).1 == 0
end Hot100
