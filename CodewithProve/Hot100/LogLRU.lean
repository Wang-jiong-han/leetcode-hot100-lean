import CodewithProve.Hot100.Eviction
namespace Hot100.P146
def write (cap : Nat) (c : Cache) (k v : Nat) : Cache × Nat :=
  let d := record c k v
  if d.distinct ≤ cap then (d,24) else
    let z := evict d d.n
    (z.1,z.2+24)
theorem write_ok (cap : Nat) (c : Cache) (k v : Nat)
    (h : Inv c) (bound : (items c).length ≤ cap) :
    let z := write cap c k v
    Inv z.1 ∧ items z.1 = (touch (items c) k v).take cap ∧ potential z.1+z.2 ≤ potential c+62 := by
  obtain ⟨a,b,w⟩ := save h k v
  have m := a.distinct
  have l := touch_length (a:=items c) k v (recent_unique _)
  unfold write
  dsimp only;split
  · exact ⟨a,by rw [← b,List.take_of_length_le (by omega)],by dsimp only;omega⟩
  · have e : (items (record c k v)).length = cap+1 := by
      rw [b] at m ⊢;split at l <;> omega
    obtain ⟨u,p,t⟩ := evicted _ _ _ a rfl e
    exact ⟨u,by rw [← b];exact p,by dsimp only;omega⟩

abbrev Runtime := Cache × List Int
def decode (a : Runtime) : Data := (items a.1,a.2)
def perform (cap : Nat) (a : Runtime) : Cmd → Runtime × Nat
  | .get k =>
    match a.1.data[k]? with
    | none => ((a.1,(-1)::a.2),8)
    | some v => ((record a.1 k v,(v:Int)::a.2),30)
  | .put k v =>
    let z := write cap a.1 k v
    ((z.1,a.2),z.2+5)

theorem perform_ok (cap : Nat) (a : Runtime) (h : Inv a.1)
    (bound : (items a.1).length ≤ cap) (cmd : Cmd) :
    let z := perform cap a cmd
    Inv z.1.1 ∧ decode z.1 = (transition cap (decode a) cmd).1 ∧
    potential z.1.1+z.2 ≤ potential a.1+68 := by
  cases cmd with
  | put k v =>
    obtain ⟨e,p,t⟩ := write_ok cap _ k v h bound
    exact ⟨e,Prod.ext p rfl,by simp only [perform];omega⟩
  | get k =>
    simp only [perform,decode,transition,h.hit]
    cases e : (items a.1).lookup k with
    | none => exact ⟨h,rfl,by simp⟩
    | some v =>
      obtain ⟨e,p,t⟩ := save h k v
      exact ⟨e,Prod.ext p rfl,by dsimp only;omega⟩

def execute (cap : Nat) (a : Runtime) : List Cmd → Runtime × Nat
  | [] => (a,2)
  | c::cs =>
    let t := perform cap a c
    let z := execute cap t.1 cs
    (z.1,t.2+z.2+5)

theorem loop_ok (cap : Nat) (a : Runtime) (s : State) (cs : List Cmd)
    (h : Inv a.1) (e : decode a = relate s) (u : OK cap s.1) :
    let z := execute cap a cs
    decode z.1 = relate (drive (step cap) s cs).1 ∧
    z.2 ≤ potential a.1+73*cs.length+2 := by
  induction cs generalizing a s with
  | nil => exact ⟨e,by simp [execute]⟩
  | cons cmd cs ih =>
    have same : items a.1 = s.1 := congrArg Prod.fst e
    obtain ⟨v,p,t⟩ := perform_ok cap _ h (by rw [same];exact u.1) cmd
    obtain ⟨z,d,_⟩ := refines cap s cmd u
    rw [e,z] at p
    obtain ⟨m,w⟩ := ih _ _ v p d
    exact ⟨m,by simp only [execute,List.length_cons];omega⟩

def empty : Cache := ⟨[],[],0,0,∅,∅⟩
def online (cap : Nat) (cs : List Cmd) :=
  let z := execute cap (empty,[]) cs
  (z.1.2.reverse,z.2+4*z.1.2.length+3)
theorem output_len (cap : Nat) (s : State) (cs : List Cmd) :
    (drive (step cap) s cs).1.2.length ≤ s.2.length+cs.length := by
  induction cs generalizing s with
  | nil => simp [drive]
  | cons c cs ih =>
    have h := ih (step cap s c)
    rw [drive,List.length_cons]
    have k : (step cap s c).2.length ≤ s.2.length+1 := by
      cases c <;> simp [step]
      split <;> simp
    dsimp only;omega

theorem online_verified (cap : Nat) (cs : List Cmd) :
    (online cap cs).1 = ((run cap cs).1.2.map readOut).reverse ∧
    OK cap (run cap cs).1.1 ∧ (online cap cs).2 ≤ 77*cs.length+5 := by
  have i : Inv empty := by constructor <;> simp [empty,log,items,recent,occ,num]
  obtain ⟨p,t⟩ := loop_ok cap (empty,[]) ([],[]) cs i rfl (by simp [OK])
  have out : (execute cap (empty,[]) cs).1.2 = (run cap cs).1.2.map readOut := congrArg Prod.snd p
  have l : (run cap cs).1.2.length ≤ cs.length := by simpa [run] using output_len cap ([],[]) cs
  have z : potential empty = 0 := rfl
  simp only [z] at t
  simp only [online,out,List.length_map]
  exact ⟨trivial,(verified cap cs).2.1,by omega⟩
#guard (online 2 [.put 1 3,.put 2 4,.get 1,.put 3 5,.get 2,.get 3]).1 == [3,-1,5]
#guard (online 0 [.put 1 6,.get 1]).1 == [-1]
end Hot100.P146
