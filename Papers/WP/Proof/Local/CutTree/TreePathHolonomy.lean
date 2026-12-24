import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Group

/-! Multiplicative transport through a tree depends on the endpoints
whenever each reversed edge carries the inverse of its forward weight. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Local.CutTree

open SimpleGraph

universe u v w
variable {V : Type u} {K : Type v} [Group K] {T : SimpleGraph V}

/-- Multiply the directed edge weights in the order of a tree walk. -/
def treeWalkProduct (w : V → V → K) {a b : V} : T.Walk a b → K
  | .nil => 1
  | @Walk.cons _ _ a c _ _ p => w a c * treeWalkProduct w p

@[simp]
theorem treeWalkProduct_nil (w : V → V → K) (a : V) :
    treeWalkProduct w (Walk.nil : T.Walk a a) = 1 := rfl

@[simp]
theorem treeWalkProduct_cons (w : V → V → K) {a b c : V}
    (h : T.Adj a b) (p : T.Walk b c) :
    treeWalkProduct w (Walk.cons h p) = w a b * treeWalkProduct w p := rfl

theorem treeWalkProduct_append (w : V → V → K) {a b c : V}
    (p : T.Walk a b) (q : T.Walk b c) :
    treeWalkProduct w (p.append q) = treeWalkProduct w p * treeWalkProduct w q := by
  induction p with
  | nil => simp
  | cons h p ih => simp only [Walk.cons_append,treeWalkProduct_cons,ih,mul_assoc]

private theorem treeWalkProduct_bypass [DecidableEq V] (hT : T.IsTree)
    (w : V → V → K) (hw : ∀ a b, T.Adj a b → w b a = (w a b)⁻¹)
    {a b : V} (p : T.Walk a b) : treeWalkProduct w p = treeWalkProduct w p.bypass := by
  induction p with
  | nil => rfl
  | @cons a b c h p ih =>
    simp only [Walk.bypass,treeWalkProduct_cons,ih]
    split_ifs with ha
    · have hP : p.bypass.takeUntil a ha = Walk.cons h.symm Walk.nil := by
        apply (hT.existsUnique_path b a).unique (p.bypass_isPath.takeUntil ha)
        exact Walk.IsPath.nil.cons (by simpa using h.ne')
      have hEq := congrArg (treeWalkProduct w) (p.bypass.take_spec ha)
      rw [treeWalkProduct_append,hP,treeWalkProduct_cons,treeWalkProduct_nil,mul_one,hw a b h] at hEq
      rw [←hEq,mul_inv_cancel_left]
    · rfl

/-- A tree admits one well-defined multiplicative transport between any
two vertices, computed by its unique path. -/
def treePathProduct (hT : T.IsTree) (w : V → V → K) (a b : V) : K :=
  treeWalkProduct w ((hT.existsUnique_path a b).exists.choose)

theorem treePathProduct_eq_walk (hT : T.IsTree)
    (w : V → V → K) (hw : ∀ a b, T.Adj a b → w b a = (w a b)⁻¹)
    {a b : V} (p : T.Walk a b) : treePathProduct hT w a b = treeWalkProduct w p := by
  classical
  have h := (hT.existsUnique_path a b).unique
    (hT.existsUnique_path a b).exists.choose_spec p.bypass_isPath
  change treeWalkProduct w (hT.existsUnique_path a b).exists.choose = _
  rw [h,←treeWalkProduct_bypass hT w hw p]

theorem treePathProduct_self (hT : T.IsTree)
    (w : V → V → K) (hw : ∀ a b, T.Adj a b → w b a = (w a b)⁻¹)
    (a : V) : treePathProduct hT w a a = 1 :=
  treePathProduct_eq_walk hT w hw Walk.nil

theorem treePathProduct_adj (hT : T.IsTree)
    (w : V → V → K) (hw : ∀ a b, T.Adj a b → w b a = (w a b)⁻¹)
    {a b : V} (h : T.Adj a b) : treePathProduct hT w a b = w a b := by
  rw [treePathProduct_eq_walk hT w hw (Walk.cons h Walk.nil),treeWalkProduct_cons,
    treeWalkProduct_nil,mul_one]

theorem treePathProduct_trans (hT : T.IsTree)
    (w : V → V → K) (hw : ∀ a b, T.Adj a b → w b a = (w a b)⁻¹)
    (a b c : V) : treePathProduct hT w a c = treePathProduct hT w a b * treePathProduct hT w b c := by
  let p := (hT.existsUnique_path a b).exists.choose
  let q := (hT.existsUnique_path b c).exists.choose
  rw [treePathProduct_eq_walk hT w hw (p.append q),treeWalkProduct_append,
    treePathProduct_eq_walk hT w hw p,treePathProduct_eq_walk hT w hw q]

private theorem treeWalkProduct_map (w : V → V → K) (F : T →g T) (c : V → K)
    (h : ∀ a b, T.Adj a b → w (F a) (F b) = c a*w a b*(c b)⁻¹)
    {a b : V} (p : T.Walk a b) :
    treeWalkProduct w (p.map F) = c a*treeWalkProduct w p*(c b)⁻¹ := by
  induction p with
  | nil => simp
  | @cons a b d e p ih =>
    rw [Walk.map_cons,treeWalkProduct_cons,treeWalkProduct_cons,h a b e,ih]
    group

/-- The vertex-change factors of the edge weights telescope along the
literal path, keeping only the factors at its endpoints. -/
theorem treePathProduct_map (hT : T.IsTree)
    (w : V → V → K) (hw : ∀ a b, T.Adj a b → w b a = (w a b)⁻¹)
    (F : T →g T) (c : V → K)
    (h : ∀ a b, T.Adj a b → w (F a) (F b) = c a*w a b*(c b)⁻¹)
    (a b : V) :
    treePathProduct hT w (F a) (F b) = c a*treePathProduct hT w a b*(c b)⁻¹ := by
  let p := (hT.existsUnique_path a b).exists.choose
  rw [treePathProduct_eq_walk hT w hw (p.map F),treeWalkProduct_map w F c h,
    treePathProduct_eq_walk hT w hw p]

#print axioms treePathProduct_self
#print axioms treePathProduct_adj
#print axioms treePathProduct_trans
#print axioms treePathProduct_map

end WP.V5.Local.CutTree
