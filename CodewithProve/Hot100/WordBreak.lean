import CodewithProve.Hot100.Squares
namespace Hot100.P139
open Amount
abbrev Word := List Char
-- For a suffix of length i, compare at most the characters of one word.
def matchesAt (a : TextAt) : Nat → Word → Bool
  | _,[] => true
  | 0,_::_ => false
  | i+1,c::s => (a i == c) && matchesAt a i s
theorem matching (a : TextAt) (i : Nat) (w : Word) :
    matchesAt a i w = true ↔ ∃ r, lettersOf a i = w ++ r := by
  induction w generalizing i with
  | nil => simp [matchesAt]
  | cons c s ih =>
    cases i <;> simp [lettersOf,matchesAt,ih]
def edges (a : TextAt) (ws : List Word) (i : Nat) :=
  (ws.filter (matchesAt a i)).map List.length

def Segment (a : TextAt) (ws : List Word) (i k : Nat) :=
  ∃ parts : List Word, (∀ w ∈ parts, w ∈ ws) ∧ parts.flatten = lettersOf a i ∧ parts.length = k

theorem suffix (a : TextAt) (w r : Word) (i : Nat) (e : lettersOf a i = w ++ r) :
    w.length ≤ i ∧ lettersOf a (i-w.length) = r := by
  induction w generalizing i with
  | nil => simp at e; simp [e]
  | cons c w ih =>
    cases i with
    | zero => simp [lettersOf] at e
    | succ i =>
      simp [lettersOf] at e
      simpa using ih i e.2

theorem law (a : TextAt) (ws : List Word) (pos : ∀ w ∈ ws, w ≠ []) :
    Law (edges a ws) (Segment a ws) := by
  constructor
  · exact ⟨[],by simp [lettersOf]⟩
  intro i k
  constructor
  · rintro ⟨parts,hp,he,hk⟩
    cases parts with
    | nil => simp [lettersOf] at he
    | cons w t =>
      have hw := hp w (by simp)
      rw [List.flatten_cons] at he
      obtain ⟨le,r⟩ := suffix a w _ _ he.symm
      have hm := (matching a _ w).mpr ⟨_,he.symm⟩
      exact ⟨w.length,List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨hw,hm⟩,rfl⟩,
        List.length_pos_iff.mpr (pos w hw),le,t.length,
        ⟨t,fun y hy => hp y (by simp [hy]),r.symm,rfl⟩,hk.symm⟩
  · rintro ⟨d,hd,_,_,j,⟨parts,hp,he,hj⟩,rfl⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
    obtain ⟨mem,hm⟩ := List.mem_filter.mp hw
    obtain ⟨r,e⟩ := (matching ..).mp hm
    have ht := (suffix a w r _ e).2
    exact ⟨w::parts,by simp [mem];exact hp,by rw [List.flatten_cons,he,ht,e],by simp [hj]⟩

def fast (s : Array Char) (ws : List Word) :=
  let z := Amount.solve (edges (fromRight s) ws) s.size
  -- Each generation of an edge list scans the dictionary, including
  -- at most two passes over each word for comparison and length.
  (z.1.isSome,z.2+s.size*(12*ws.flatten.length+8*ws.length+2)+1)
theorem verified (s : Array Char) (ws : List Word) (pos : ∀ w ∈ ws, w ≠ []) :
    ((fast s ws).1 = true ↔ ∃ parts : List Word, (∀ w ∈ parts, w ∈ ws) ∧ parts.flatten = s.toList) ∧
    (fast s ws).2 ≤ s.size*(12*ws.flatten.length+20*ws.length+10)+7 := by
  obtain ⟨g,w⟩ := solved _ _ (law (fromRight s) ws pos) s.size ws.length
    (by intro i; simp only [edges,List.length_map];exact List.length_filter_le ..)
  have aux (p : Nat → Prop) (x : Cell) (h : Good p x) : x.isSome = true ↔ ∃ k, p k := by
    cases x with
    | none => simp [Good] at h; simp [h]
    | some k => exact ⟨fun _ => ⟨k,h.1⟩,fun _ => rfl⟩
  simp only [fast,aux _ _ g,Segment,decodeRight]
  refine ⟨?_,?_⟩
  · constructor
    · rintro ⟨_,l,m,e,_⟩;exact ⟨l,m,e⟩
    · rintro ⟨l,m,e⟩;exact ⟨_,l,m,e,rfl⟩
  simp only [Nat.mul_add,Nat.mul_left_comm s.size 12,Nat.mul_left_comm s.size 20,
    Nat.mul_left_comm s.size 8] at w ⊢
  omega
#guard (fast "leetcode".toList.toArray ["leet".toList,"code".toList]).1
end Hot100.P139
