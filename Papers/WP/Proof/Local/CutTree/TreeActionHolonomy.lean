import Papers.WP.Proof.Local.CutTree.TreePathHolonomy
import Mathlib.Algebra.Group.Action.Defs

/-! On the actual dual tree, an equivariant system of multiplicative
edge transports gives a homomorphism on the acting group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Local.CutTree

open SimpleGraph

universe u v w
variable {V : Type u} {K : Type v} {Γ : Type w} [Group K] [Group Γ]
  [MulAction Γ V] {T : SimpleGraph V}

/-- A single oriented edge and its translates in the vertex action. -/
def orbitDirectedEdge (a b x y : V) : Prop :=
  ∃ g : Γ, g • a = x ∧ g • b = y

variable (hT : T.IsTree)
  (hAct : ∀ g : Γ, ∀ a b : V, T.Adj a b → T.Adj (g • a) (g • b))
  (w : V → V → K) (hw : ∀ a b, T.Adj a b → w b a = (w a b)⁻¹)
  (c : Γ → V → K) (hUnit : ∀ a, c 1 a = 1)
  (hMul : ∀ g h a, c (g*h) a = c g (h • a) * c h a)
  (hEquiv : ∀ g a b, T.Adj a b → w (g • a) (g • b) = c g a * w a b * (c g b)⁻¹)

private def graphTransport (g : Γ) : T →g T :=
  ⟨fun a => g • a,fun h => hAct g _ _ h⟩

include hAct hw hEquiv in
private theorem path_mul_smul (g : Γ) (a b : V) :
    treePathProduct hT w (g • a) (g • b) =
      c g a * treePathProduct hT w a b * (c g b)⁻¹ :=
  treePathProduct_map hT w hw (graphTransport hAct g) (c g) (hEquiv g) a b

include hAct hw hUnit hMul hEquiv in
/-- Multiplicative tree transport and the actual vertex-change cocycle
combine to a genuine group homomorphism. -/
def treeActionHolonomy (a : V) : Γ →* K where
  toFun g := treePathProduct hT w a (g • a) * c g a
  map_one' := by rw [one_smul,treePathProduct_self hT w hw,hUnit,mul_one]
  map_mul' g h := by
    rw [mul_smul,treePathProduct_trans hT w hw a (g • a) (g • (h • a)),
      path_mul_smul hT hAct w hw c hEquiv g a (h • a),hMul]
    group

@[simp]
theorem treeActionHolonomy_apply (a : V) (g : Γ) :
    treeActionHolonomy hT hAct w hw c hUnit hMul hEquiv a g =
      treePathProduct hT w a (g • a) * c g a := rfl

theorem treeActionHolonomy_of_fixed (a : V) (g : Γ) (hg : g • a = a) :
    treeActionHolonomy hT hAct w hw c hUnit hMul hEquiv a g = c g a := by
  rw [treeActionHolonomy_apply,hg,treePathProduct_self hT w hw,one_mul]

theorem treeActionHolonomy_of_adjacent (a : V) (g : Γ) (hg : T.Adj a (g • a)) :
    treeActionHolonomy hT hAct w hw c hUnit hMul hEquiv a g = w a (g • a) * c g a := by
  rw [treeActionHolonomy_apply,treePathProduct_adj hT w hw hg]

#print axioms treeActionHolonomy
#print axioms treeActionHolonomy_of_fixed
#print axioms treeActionHolonomy_of_adjacent

end WP.V5.Local.CutTree
