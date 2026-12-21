import CodewithProve.Hot100.MinimumWindow
namespace Hot100.P239
abbrev Values := List Int
abbrev Pile := List (Int × Int)
abbrev Queue := Pile × Pile
def push (x : Int) (s : Pile) := (x,(s.head?.map Prod.snd).elim x (max x))::s
def pack : Values → Pile
  | [] => []
  | x::xs => push x (pack xs)
theorem stored (a : Values) :
    (pack a).head?.map Prod.snd = a.max? ∧ (pack a).map Prod.fst = a := by
  induction a with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp only [pack,push,List.head?_cons,Option.map_some,List.map_cons,ih.2,List.max?_cons]
    rw [ih.1];simp

def join : Option Int → Option Int → Option Int
  | none,b => b
  | x,none => x
  | some x,some y => some (max x y)
theorem combined (a b : Values) : (a++b.reverse).max? = join a.max? b.max? := by
  have eq (l r : Values) : (l++r).max? = join l.max? r.max? := by
    induction l with
    | nil => simp [join]
    | cons x xs ih =>
      rw [List.cons_append,List.max?_cons,ih,List.max?_cons]
      cases xs.max? <;> cases r.max? <;> simp [join,Int.max_assoc]
  rw [eq]
  have e : b.reverse.max? = b.max? := by
    cases h : b.max? with
    | none => simp [List.max?_eq_none_iff.mp h]
    | some v => simpa [List.max?_eq_some_iff] using h
  rw [e]
def Rep (q : Queue) (a : Values) (b : Nat) :=
  ∃ f r : Values, q = (pack f,pack r) ∧ a = f++r.reverse ∧ b = r.length

def top (q : Queue) := (join (q.1.head?.map Prod.snd) (q.2.head?.map Prod.snd)).getD 0
def slide (q : Queue) (x : Int) : Queue × Nat :=
  match q.1 with
  | _::f => ((f,push x q.2),10)
  | [] =>
    let r := q.2.map Prod.fst
    (((pack r.reverse).tail,push x []),16*r.length+10)
theorem slid (q : Queue) (a : Values) (b : Nat) (x : Int) (h : Rep q a b) (ne : a ≠ []) :
    ∃ b', Rep (slide q x).1 (a.tail++[x]) b' ∧ (slide q x).2 + 16*b' ≤ 16*b+26 := by
  obtain ⟨f,r,rfl,rfl,rfl⟩ := h
  cases f with
  | nil =>
    have aux (l : Values) : (pack l).tail = pack l.tail := by cases l <;> rfl
    simp only [slide,pack,(stored r).2,aux,List.nil_append]
    exact ⟨1,⟨_,[x],rfl,rfl,rfl⟩,by omega⟩
  | cons y ys =>
    refine ⟨r.length+1,⟨ys,x::r,rfl,by simp,rfl⟩,?_⟩
    change 10+16*(r.length+1) ≤ _
    omega

def collect (q : Queue) : Values → Values × Nat
  | [] => ([top q],8)
  | x::xs =>
    let v := slide q x
    let z := collect v.1 xs
    (top q::z.1,z.2+v.2+10)

theorem front (q : Queue) (p s : Values) (b : Nat) (h : Rep q p b) :
    top q = value (p++s) p.length 0 := by
  unfold value
  rw [List.drop_zero,List.take_left]
  obtain ⟨f,r,rfl,rfl,rfl⟩ := h
  simp [top,stored,combined]

theorem collected (q : Queue) (p s : Values) (b : Nat) (h : Rep q p b) (ne : p ≠ []) :
    (collect q s).1 = (List.range (s.length+1)).map (value (p++s) p.length) ∧
    (collect q s).2 ≤ 36*s.length+16*b+8 := by
  induction s generalizing q p b with
  | nil =>
    exact ⟨congrArg (fun v => [v]) (front q p [] b h),by simp [collect]⟩
  | cons x xs ih =>
    obtain ⟨b',rh,c⟩ := slid q p b x h ne
    obtain ⟨e,w⟩ := ih _ _ _ rh (by simp)
    have shift : value (p++x::xs) p.length ∘ Nat.succ =
        value (p.tail++[x]++xs) (p.tail++[x]).length := by
      cases p with
      | nil => contradiction
      | cons y ys => funext i;simp [value]
    have first : top q = value (p++x::xs) p.length 0 := front _ _ _ _ h
    rw [collect,List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,shift]
    exact ⟨by simp only [first,e],by simp only;omega⟩

def fast (a : Values) (k : Nat) :=
  let r := collect (pack (a.take k),[]) (a.drop k)
  (r.1,r.2+16*k+5)
theorem verified (a : Values) (k : Nat) (h : 0 < k) (hk : k ≤ a.length) :
    (fast a k).1 = (domain a k).map (value a k) ∧ (fast a k).2 ≤ 36*a.length+13 := by
  have l : (a.take k).length = k := by simp;omega
  have ne := List.length_pos_iff.mp (by omega : 0 < (a.take k).length)
  obtain ⟨e,c⟩ := collected (pack (a.take k),[]) (a.take k) (a.drop k) 0
    ⟨_,[],rfl,by simp,rfl⟩ ne
  rw [List.take_append_drop,l,List.length_drop,show a.length-k+1=a.length+1-k by omega] at e
  rw [List.length_drop] at c
  exact ⟨e,by simp only [fast];omega⟩
#guard (fast [1,3,-1,-3,5,3,6,7] 3).1 == [3,3,5,5,6,7]
end Hot100.P239
