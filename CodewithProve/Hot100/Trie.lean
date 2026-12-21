import CodewithProve.Hot100.Consecutive
namespace Hot100.P208
-- A letter is its zero-based offset in the lowercase English alphabet.
abbrev Letter := Fin 26
abbrev Word := List Letter

inductive Trie where
  | empty
  | node (terminal : Bool) (branches : Array Trie)
def child : Trie → Letter → Trie
  | .empty,_ => .empty
  | .node _ a,i => a[i.val]?.getD .empty
def terminal : Trie → Bool
  | .empty => false
  | .node b _ => b
def live : Trie → Bool
  | .empty => false
  | .node .. => true

def link (t : Trie) (x : Letter) (v : Trie) : Trie :=
  .node (terminal t) (Array.ofFn fun y : Letter => if y = x then v else child t y)
theorem edge (t : Trie) (x y : Letter) (v : Trie) :
    child (link t x v) y = if y = x then v else child t y := by
  simp [child,link,y.isLt]

def put (t : Trie) : Word → Trie × Nat
  | [] => (.node true (Array.ofFn fun i : Letter => child t i),110)
  | x::xs =>
    let r := put (child t x) xs
    (link t x r.1,r.2+180)
def locate (t : Trie) : Word → Trie × Nat
  | [] => (t,2)
  | x::xs =>
    let r := locate (child t x) xs
    (r.1,r.2+6)
def ask (t : Trie) (exactWord : Bool) (w : Word) :=
  let z := locate t w
  (if exactWord then terminal z.1 else live z.1,z.2+3)

theorem costs (t : Trie) (w : Word) (b : Bool) :
    (put t w).2 = 180*w.length+110 ∧ (ask t b w).2 = 6*w.length+5 := by
  unfold ask
  induction w generalizing t with
  | nil => simp [put,locate]
  | cons x xs ih =>
    obtain ⟨u,v⟩ := ih (child t x)
    simp only at v
    simp only [put,locate,List.length_cons];omega

theorem update (t : Trie) (u w : Word) (b : Bool) :
    (ask (put t u).1 b w).1 = true ↔
      (if b then w = u else w <+: u) ∨ (ask t b w).1 = true := by
  unfold ask
  induction u generalizing w t with
  | nil =>
    cases w with
    | nil => cases b <;> simp [put,locate,terminal,live]
    | cons x xs =>
      have e : child (put t []).1 x = child t x := by
        simp [put,child,x.isLt]
      simp [locate,e]
  | cons x xs ih =>
    cases w with
    | nil => cases b <;> simp [locate,put,terminal,link,live]
    | cons y ys =>
      rw [put,locate,locate]
      simp only [edge]
      by_cases he : y = x
      · subst y
        simp only [↓reduceIte,ih]
        cases b <;> simp
      · cases b <;> simp [he]

def wordsTrie : List Word → Trie × Nat
  | [] => (.empty,2)
  | w::ws =>
    let r := wordsTrie ws
    let z := put r.1 w
    (z.1,r.2+z.2+3)
theorem verified (ws : List Word) (w : Word) (b : Bool) :
    ((ask (wordsTrie ws).1 b w).1 = true ↔
      ∃ u ∈ ws, if b then w = u else w <+: u) ∧
    (wordsTrie ws).2 = 180*ws.flatten.length+113*ws.length+2 ∧
    (ask (wordsTrie ws).1 b w).2 = 6*w.length+5 := by
  refine ⟨?_,?_,(costs ..).2⟩
  · induction ws with
    | nil =>
      have e : (locate .empty w).1 = .empty := by induction w <;> simp_all [locate,child]
      cases b <;> simp [wordsTrie,ask,e,terminal,live]
    | cons v vs ih =>
      simp only [wordsTrie,update,ih];simp
  · clear w
    induction ws with
    | nil => simp [wordsTrie]
    | cons x xs ih =>
      simp only [wordsTrie,List.flatten_cons,List.length_append,List.length_cons,
        (costs _ _ b).1,ih];omega
#guard (ask (wordsTrie [[0,1,2]]).1 false [0,1]).1
#guard !(ask (wordsTrie [[0,1,2]]).1 true [0,1]).1
end Hot100.P208
