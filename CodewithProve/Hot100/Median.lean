import CodewithProve.Hot100.Membership
namespace Hot100.P4
-- Logical multisets of values at indices on the two sides of a cut.
def Left (a b : AtKey) (i j : Nat) (x : Int) :=
  (∃ k < i, a k = x) ∨ (∃ k < j, b k = x)
def Right (a b : AtKey) (m n i j : Nat) (x : Int) :=
  (∃ k, i ≤ k ∧ k < m ∧ a k = x) ∨ (∃ k, j ≤ k ∧ k < n ∧ b k = x)

def Median2 (a b : AtKey) (m n : Nat) (v : Int) :=
  ∃ i j x, i ≤ m ∧ j ≤ n ∧ i+j = (m+n+1)/2 ∧
    Left a b i j x ∧ (∀ y, Left a b i j y → y ≤ x) ∧
    (∀ y, Right a b m n i j y → x ≤ y) ∧
    (if (m+n)%2 = 1 then v = x+x else
      ∃ z, Right a b m n i j z ∧ (∀ y, Right a b m n i j y → z ≤ y) ∧ v = x+z)

def short (a b : AtKey) (h k : Nat) := decide (a k < b (h-k-1))
def low (a b : AtKey) (i j : Nat) :=
  if i = 0 then b (j-1) else if j = 0 then a (i-1) else max (a (i-1)) (b (j-1))
def high (a b : AtKey) (m n i j : Nat) :=
  if i = m then b j else if j = n then a i else min (a i) (b j)
def fast (a b : AtKey) (m n : Nat) :=
  let h := (m+n+1)/2
  let p := boundary (short a b h) m
  let i := p.1
  let j := h-i
  let x := low a b i j
  let y := if (m+n)%2 = 1 then x else high a b m n i j
  (x+y,18*p.2+25)

theorem maxLeft (a b : AtKey) (i j : Nat) (pos : 0 < i+j) :
    Left a b i j (low a b i j) ∧
    (0 < i → a (i-1) ≤ low a b i j) ∧ (0 < j → b (j-1) ≤ low a b i j) := by
  unfold low
  split
  · exact ⟨.inr ⟨j-1,by omega,rfl⟩,by omega,by omega⟩
  split
  · exact ⟨.inl ⟨i-1,by omega,rfl⟩,by omega,by omega⟩
  refine ⟨?_,by omega,by omega⟩
  by_cases e : a (i-1) ≤ b (j-1)
  · exact .inr ⟨j-1,by omega,by omega⟩
  · exact .inl ⟨i-1,by omega,by omega⟩

theorem minRight (a b : AtKey) (m n i j : Nat) (hi : i ≤ m) (hj : j ≤ n) (pos : i+j < m+n) :
    Right a b m n i j (high a b m n i j) ∧
    (i < m → high a b m n i j ≤ a i) ∧ (j < n → high a b m n i j ≤ b j) := by
  unfold high
  split
  · exact ⟨.inr ⟨j,by omega,by omega,rfl⟩,by omega,by omega⟩
  split
  · exact ⟨.inl ⟨i,by omega,by omega,rfl⟩,by omega,by omega⟩
  refine ⟨?_,by omega,by omega⟩
  by_cases e : a i ≤ b j
  · exact .inl ⟨i,by omega,by omega,by omega⟩
  · exact .inr ⟨j,by omega,by omega,by omega⟩

-- Put the shorter array first. Key comparisons stay within valid indices
-- since k < m implies 1 ≤ h-k ≤ n. Integers represent twice the median.
theorem verified (a b : AtKey) (m n q : Nat) (ha : MonotoneOn a m) (hb : MonotoneOn b n)
    (len : m ≤ n) (ne : 0 < m+n) (hq : m < 2^q) :
    Median2 a b m n (fast a b m n).1 ∧ (fast a b m n).2 ≤ 18*q+25 := by
  let h := (m+n+1)/2
  have hh : h = (m+n+1)/2 := rfl
  let p := boundary (short a b h) m
  have cut : CutAt (short a b h) m p.1 := boundary_ok _ _ (by
    intro u v uv vm
    have hx := ha u v uv vm
    have hy := hb (h-v-1) (h-u-1) (by omega) (by omega)
    simp [short];omega)
  let i := p.1
  let j := h-i
  have hi : i ≤ m := cut.1
  have hj : j ≤ n := by unfold j;omega
  have he : i+j = h := by unfold j;omega
  have ba : i < m → b (j-1) ≤ a i := by
    intro e
    have z := cut.2 i e
    change short a b h i = true ↔ i < i at z
    simp [short] at z
    exact z
  have ab : 0 < i → a (i-1) ≤ b j := by
    intro e
    have z := (cut.2 (i-1) (by omega)).mpr (show i-1 < i by omega)
    simp [short,show h-(i-1)-1 = j by omega] at z
    omega
  obtain ⟨hx,ax,bx⟩ := maxLeft a b i j (by omega)
  have ticks : p.2 ≤ q := P35.bisect_cost _ _ _ q hq
  refine ⟨⟨i,j,low a b i j,hi,hj,he,hx,?_,?_,?_⟩,Nat.add_le_add_right (Nat.mul_le_mul_left 18 ticks) 25⟩
  · rintro _ (⟨k,hk,rfl⟩|⟨k,hk,rfl⟩)
    · exact Int.le_trans (ha k (i-1) (by omega) (by omega)) (ax (by omega))
    · exact Int.le_trans (hb k (j-1) (by omega) (by omega)) (bx (by omega))
  · have separate (x y : Int) (l : Left a b i j x) (r : Right a b m n i j y) : x ≤ y := by
      rcases l with ⟨s,hs,rfl⟩|⟨s,hs,rfl⟩ <;> rcases r with ⟨t,ht,u,rfl⟩|⟨t,ht,u,rfl⟩
      · exact ha _ _ (by omega) u
      · exact Int.le_trans (ha s (i-1) (by omega) (by omega))
          (Int.le_trans (ab (by omega)) (hb j t ht u))
      · exact Int.le_trans (hb s (j-1) (by omega) (by omega))
          (Int.le_trans (ba (by omega)) (ha i t ht u))
      · exact hb _ _ (by omega) u
    exact fun y => separate _ y hx
  · split
    · rename_i e; simp only [fast,e,↓reduceIte];rfl
    · obtain ⟨hz,za,zb⟩ := minRight a b m n i j hi hj (by omega)
      refine ⟨_,hz,?_,?_⟩
      · rintro _ (⟨k,hk,u,rfl⟩|⟨k,hk,u,rfl⟩)
        · exact Int.le_trans (za (by omega)) (ha _ _ hk u)
        · exact Int.le_trans (zb (by omega)) (hb _ _ hk u)
      · rename_i e
        simp only [fast,ite_eq_right e]; rfl
#guard (fast (fun _ => 2) (fun i => if i = 0 then 1 else 3) 1 2).1 == 4
end Hot100.P4
