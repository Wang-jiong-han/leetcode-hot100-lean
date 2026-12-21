import CodewithProve.Hot100.Rows
namespace Hot100.P236
open Tree

def Contains (a b : Int) (t : Tree) := a ∈ inorder t ∧ b ∈ inorder t
-- A common ancestor is lowest precisely when neither child contains both.
inductive Lowest (a b : Int) : Tree → Int → Prop
  | root {v l r} : Contains a b (node v l r) → ¬Contains a b l → ¬Contains a b r →
      Lowest a b (node v l r) v
  | left {v l r w} : Lowest a b l w → Lowest a b (node v l r) w
  | right {v l r w} : Lowest a b r w → Lowest a b (node v l r) w

theorem absent (a b : Int) (t : Tree) : solve a b t = none ↔ a ∉ inorder t ∧ b ∉ inorder t := by
  induction t with
  | nil => simp [inorder,solve]
  | node v l r il ir =>
    rw [solve,inorder]
    simp only [List.mem_append,List.mem_singleton,Bool.or_eq_true,beq_iff_eq]
    cases el : solve a b l <;> cases er : solve a b r <;> rw [el] at il <;> rw [er] at ir <;> grind

theorem spec (a b : Int) (t : Tree) (hu : (inorder t).Nodup) (ht : Contains a b t) :
    ∃ w, solve a b t = some w ∧ Lowest a b t w := by
  induction t with
  | nil => simp [Contains,inorder] at ht
  | node v l r il ir =>
    simp only [inorder,List.append_assoc,List.singleton_append] at hu
    obtain ⟨hl,hr,hd⟩ := List.nodup_append.mp hu
    obtain ⟨hv,hr⟩ := List.nodup_cons.mp hr
    have vl : v ∉ inorder l := fun e => hd v e v (by simp) rfl
    have sep (x : Int) (h : x ∈ inorder l) : x ∉ inorder r :=
      fun e => hd x h x (by simp [e]) rfl
    rw [solve]
    by_cases h : Contains a b l
    · obtain ⟨w,e,f⟩ := il hl h
      have er := (absent a b r).mpr ⟨sep a h.1,sep b h.2⟩
      have ha : v ≠ a := by intro he; rw [he] at vl; exact vl h.1
      have hb : v ≠ b := by intro he; rw [he] at vl; exact vl h.2
      exact ⟨w,by simp [ha,hb,e,er],.left f⟩
    by_cases k : Contains a b r
    · obtain ⟨w,e,f⟩ := ir hr k
      have el := (absent a b l).mpr ⟨fun y => sep a y k.1,fun y => sep b y k.2⟩
      have ha : v ≠ a := by intro he; rw [he] at hv; exact hv k.1
      have hb : v ≠ b := by intro he; rw [he] at hv; exact hv k.2
      exact ⟨w,by simp [ha,hb,e,el],.right f⟩
    refine ⟨v,?_,.root ht h k⟩
    split
    · rfl
    · rename_i ne
      simp only [Contains,inorder,List.mem_append,List.mem_singleton] at ht h k
      have el : solve a b l ≠ none := by rw [Ne,absent];grind
      have er : solve a b r ≠ none := by rw [Ne,absent];grind
      cases e : solve a b l <;> cases f : solve a b r <;> simp_all

theorem verified (a b : Int) (t : Tree) (hu : (inorder t).Nodup) (ht : Contains a b t) :
    (∃ w, (run t a b).1 = some w ∧ Lowest a b t w) ∧ (run t a b).2 = size t := by
  rw [correct,cost]
  exact ⟨spec a b t hu ht,rfl⟩
end Hot100.P236
