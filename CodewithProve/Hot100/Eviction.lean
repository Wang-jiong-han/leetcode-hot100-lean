import CodewithProve.Hot100.LogQueue
namespace Hot100.P146
def peel (d : Cache) (k : Nat) : Cache :=
  { d with front := d.front.tail, n := d.n-1,
           counts := d.counts.insert k (num d k-1),
           data := if num d k = 1 then d.data.erase k else d.data,
           distinct := if num d k = 1 then d.distinct-1 else d.distinct }

theorem peeled {d} (h : Inv d) {k v xs} (e : d.front = (k,v)::xs) :
    let r := peel d k
    Inv r ∧ d.n = r.n+1 ∧ potential r + 32 = potential d ∧
    items d = items r ++ (if num d k = 1 then [(k,v)] else []) := by
  let r := peel d k
  have el : log d = log r ++ [(k,v)] := by simp [r,peel,log,e]
  have norm (i : Nat) : num d i = occ (log r) i + if k = i then 1 else 0 := by
    rw [h.counts,el,(count_add ..).2]
  have one : num d k = 1 ↔ (log r).lookup k = none := by
    rw [← absent,norm];simp
  have rel : items d = items r ++ (if num d k = 1 then [(k,v)] else []) := by
    unfold items;rw [el,recent_snoc];split <;> simp_all only [↓reduceIte,List.append_nil]
  have len := h.len
  rw [el,List.length_append,List.length_singleton] at len
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,rel⟩
  · change d.n-1 = (log r).length;omega
  · have m := h.distinct
    rw [rel,List.length_append] at m
    change (if num d k = 1 then d.distinct-1 else d.distinct) = (items r).length
    split <;> simp_all only [↓reduceIte,List.length_singleton,List.length_nil] <;> omega
  · intro i
    change (if num d k = 1 then d.data.erase k else d.data)[i]? = (log r).lookup i
    split
    · rename_i z
      rw [Std.HashMap.getElem?_erase,h.data,el,List.lookup_append]
      by_cases u : k = i
      · subst i;simp [one.mp z]
      · simp [u,Ne.symm u]
    · rename_i z
      rw [h.data,el,List.lookup_append]
      by_cases u : k = i
      · subst i
        cases m : (log r).lookup k with
        | none => exact (z (one.mpr m)).elim
        | some => rfl
      · simp [Ne.symm u]
  · intro i
    change ((d.counts.insert k (num d k-1))[i]?).getD 0 = occ (log r) i
    rw [Std.HashMap.getElem?_insert]
    by_cases u : k = i
    · subst i;simp [norm]
    · simp [u];change num d i = _;simp [norm,u]
  · change d.n = d.n-1+1;omega
  · simp only [potential,peel];omega

def evict (c : Cache) : Nat → Cache × Nat
  | 0 => (c,2)
  | n+1 =>
    let z := ready c
    match z.1.front with
    | [] => (c,2)
    | (k,_)::_ =>
      let r := peel z.1 k
      if num z.1 k = 1 then (r,z.2+28)
      else
        let t := evict r n
        (t.1,t.2+z.2+29)

theorem evicted (c : Cache) (n cap : Nat) (h : Inv c) (len : c.n = n)
    (full : (items c).length = cap+1) :
    let r := evict c n
    Inv r.1 ∧ items r.1 = (items c).take cap ∧ potential r.1+r.2 ≤ potential c := by
  induction n generalizing c with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (h.len.symm.trans len)
    simp [items,e,recent] at full
  | succ n ih =>
    obtain ⟨a,b,j,w,ne⟩ := ready_ok h (by omega)
    have rel : items (ready c).1 = items c := congrArg recent b
    cases e : (ready c).1.front with
    | nil => contradiction
    | cons p xs =>
      rcases p with ⟨k,v⟩
      obtain ⟨u,l,cost,eq⟩ := peeled a e
      rw [rel] at eq
      simp only [evict,e];split
      · rename_i hit
        rw [ite_eq_left hit] at eq
        rw [eq,List.length_append,List.length_singleton] at full
        exact ⟨u,by rw [eq,List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)],by dsimp only;omega⟩
      · rename_i miss
        rw [ite_eq_right miss,List.append_nil] at eq
        obtain ⟨i,y,t⟩ := ih _ u (by omega) (by rw [← eq];exact full)
        exact ⟨i,by rw [eq];exact y,by dsimp only;omega⟩
end Hot100.P146
