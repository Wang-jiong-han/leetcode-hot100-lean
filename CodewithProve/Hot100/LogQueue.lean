import CodewithProve.Hot100.LogOrder
namespace Hot100.P146
abbrev Table := Std.HashMap Nat Nat
structure Cache where
  front : Store
  back : Store
  n : Nat
  distinct : Nat
  data : Table
  counts : Table
def log (c : Cache) := c.back ++ c.front.reverse
def items (c : Cache) := recent (log c)
def potential (c : Cache) := 32*c.n+6*c.back.length
def num (c : Cache) (k : Nat) := c.counts[k]?.getD 0
structure Inv (c : Cache) : Prop where
  len : c.n = (log c).length
  distinct : c.distinct = (items c).length
  data : ∀ i, c.data[i]? = (log c).lookup i
  counts : ∀ i, num c i = occ (log c) i
theorem Inv.hit {c} (h : Inv c) (i : Nat) : c.data[i]? = (items c).lookup i := by
  rw [items,recent_lookup,h.data]

def record (c : Cache) (k v : Nat) : Cache :=
  { c with back := (k,v)::c.back, n := c.n+1,
           distinct := c.distinct + (if c.data[k]? = none then 1 else 0),
           data := c.data.insert k v, counts := c.counts.insert k (num c k+1) }
theorem save {c} (h : Inv c) (k v : Nat) :
    Inv (record c k v) ∧ items (record c k v) = touch (items c) k v ∧
    potential (record c k v) = potential c+38 := by
  have e : log (record c k v) = (k,v)::log c := rfl
  have rel : items (record c k v) = touch (items c) k v := rfl
  refine ⟨⟨?_,?_,?_,?_⟩,rel,by simp [potential,record,Nat.mul_succ];omega⟩
  · rw [e,List.length_cons,← h.len];rfl
  · rw [rel,touch_length (a:=items c) k v (recent_unique _)]
    simp only [record,h.hit,h.distinct]
  · intro i
    rw [← recent_lookup,← show items (record c k v) = recent (log (record c k v)) from rfl,rel,lookup_touch]
    simp [record,Std.HashMap.getElem?_insert,h.hit]
  · intro i
    rw [e,(count_add ..).1,← h.counts]
    change ((c.counts.insert k (num c k+1))[i]?).getD 0 = _
    rw [Std.HashMap.getElem?_insert]
    by_cases he : k = i <;> simp [he,num]

-- Queue rebalancing. A record can move from the back to the front once.
def ready (c : Cache) : Cache × Nat :=
  if c.front.isEmpty then
    ({c with front := c.back.reverse, back := []},6*c.back.length+3)
  else (c,3)
theorem ready_ok {c} (h : Inv c) (ne : c.n > 0) :
    Inv (ready c).1 ∧ log (ready c).1 = log c ∧ (ready c).1.n = c.n ∧
    potential (ready c).1+(ready c).2 = potential c+3 ∧ (ready c).1.front ≠ [] := by
  unfold ready;split
  · rename_i e;simp at e
    refine ⟨?_,by simp [log,e],rfl,by simp [potential];omega,?_⟩
    · rcases h with ⟨a,b,d,g⟩
      constructor <;> simp_all [items,log,num]
    · have := h.len;simp [log,e] at this
      simp;intro z;rw [z] at this;simp at this;omega
  · exact ⟨h,rfl,rfl,rfl,by simp_all⟩
end Hot100.P146
