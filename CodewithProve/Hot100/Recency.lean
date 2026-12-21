import CodewithProve.Hot100.Trie
namespace Hot100.P146
-- Refinement of the recency list by an ordered dictionary API. The
-- concrete list interpreter also charges traversal rather than treating
-- this interpreter itself as a constant-time implementation.
abbrev Store := List (Nat × Nat)
def OK (cap : Nat) (q : Store) :=
  q.length ≤ cap ∧ q.Pairwise (fun x y => x.1 ≠ y.1)

def touch (q : Store) (k v : Nat) := (k,v)::q.filter (fun p => p.1 != k)
theorem unique {cap : Nat} {q : Store} (h : OK cap q) (k v : Nat) :
    (touch q k v).Pairwise (fun x y => x.1 ≠ y.1) := by
  rw [touch,List.pairwise_cons]
  exact ⟨fun p hp => by have e := (List.mem_filter.mp hp).2;simp at e;exact Ne.symm e,
    h.2.filter _⟩

theorem hit {q : Store} {k v : Nat} (e : q.lookup k = some v) :
    (touch q k v).length ≤ q.length := by
  obtain ⟨u,r,rfl,_⟩ := List.lookup_eq_some_iff.mp e
  have l := List.length_filter_le (fun p : Nat × Nat => p.1 != k) u
  have t := List.length_filter_le (fun p : Nat × Nat => p.1 != k) r
  simp [touch];omega

def readOut (v : Option Nat) : Int := v.elim (-1) Int.ofNat
abbrev Data := Store × List Int
def transition (cap : Nat) (s : Data) : Cmd → Data × Nat × Nat
  | .put k v =>
    let q := touch s.1 k v
    ((q.take cap,s.2),4,12*s.1.length+16)
  | .get k =>
    match s.1.lookup k with
    | none => ((s.1,(-1)::s.2),1,6*s.1.length+6)
    | some v => ((touch s.1 k v,(v:Int)::s.2),3,12*s.1.length+12)
def relate (s : State) : Data := (s.1,s.2.map readOut)
theorem refines (cap : Nat) (s : State) (c : Cmd) (h : OK cap s.1) :
    let r := transition cap (relate s) c
    r.1 = relate (step cap s c) ∧ OK cap (step cap s c).1 ∧
    r.2.1 ≤ 4 ∧ r.2.2 ≤ 12*cap+16 := by
  have l := h.1
  cases c with
  | put k v =>
    refine ⟨rfl,⟨?_,(unique h k v).take⟩,by simp [transition],?_⟩
    · simp [step];omega
    · simp only [transition,relate];omega
  | get k =>
    cases e : s.1.lookup k with
    | none =>
      simp only [transition,relate,step,e]
      exact ⟨rfl,h,by decide,by omega⟩
    | some v =>
      simp only [transition,relate,step,e]
      exact ⟨rfl,⟨Nat.le_trans (hit e) l,unique h k v⟩,by decide,by omega⟩

def process (cap : Nat) (s : Data) : List Cmd → Data × Nat × Nat
  | [] => (s,0,2)
  | c::cs =>
    let r := transition cap s c
    let z := process cap r.1 cs
    (z.1,r.2.1+z.2.1,r.2.2+z.2.2+6)
theorem trace (cap : Nat) (s : State) (cs : List Cmd) (h : OK cap s.1) :
    let r := process cap (relate s) cs
    r.1 = relate (drive (step cap) s cs).1 ∧ OK cap r.1.1 ∧
    r.2.1 ≤ 4*cs.length ∧ r.2.2 ≤ cs.length*(12*cap+22)+2 := by
  induction cs generalizing s with
  | nil => exact ⟨rfl,h,by simp [process],by simp [process]⟩
  | cons c cs ih =>
    obtain ⟨e,h',u,v⟩ := refines cap s c h
    obtain ⟨p,d,b,w⟩ := ih _ h'
    simp only [process,e,drive,List.length_cons,Nat.succ_mul cs.length]
    exact ⟨p,d,by omega,by omega⟩

def fast (cap : Nat) (cs : List Cmd) :=
  let r := process cap ([],[]) cs
  (r.1.2.reverse,r.2.1,r.2.2+4*cs.length+2)
theorem verified (cap : Nat) (cs : List Cmd) :
    (fast cap cs).1 = ((run cap cs).1.2.map readOut).reverse ∧ OK cap (run cap cs).1.1 ∧
    (fast cap cs).2.1 ≤ 4*cs.length ∧ (fast cap cs).2.2 ≤ cs.length*(12*cap+26)+4 := by
  obtain ⟨e,h,u,v⟩ := trace cap ([],[]) cs (by simp [OK])
  rw [e] at h
  change (process cap ([],[]) cs).1 = _ at e
  simp only [fast,e,run,relate]
  rw [Nat.mul_add cs.length _ 22] at v
  rw [Nat.mul_add cs.length _ 26]
  exact ⟨trivial,h,u,by simp only [relate,List.map_nil] at v;omega⟩
#guard (fast 1 [.put 1 8,.get 1,.put 2 7,.get 1]).1 == [8,-1]
end Hot100.P146
