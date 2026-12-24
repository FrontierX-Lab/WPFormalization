import Papers.WP.Proof.Local.Representation.QuotientArea
import Papers.WP.Proof.Local.T0.PSLFreeActionOrdinaryTorsion
import Mathlib.Topology.Homotopy.Lifting

/-! Fundamental-group monodromy for the exact effective deck in the
coherent-lift target, on its actual native projective orbit surface. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation

/-- The original subgroup as an actual native surface group. -/
def nativeSurfaceGroup (Γ : Subgroup PSL2) [d : DiscreteTopology Γ]
    (hTF : TorsionFree Γ) : SurfaceGroup :=
  ⟨⟨{toSubgroup := Γ, isClosed' := Subgroup.isClosed_of_discreteTopology}⟩, d, hTF⟩

private theorem nativeAction_free (Γ : Subgroup PSL2) [DiscreteTopology Γ]
    (hTF : TorsionFree Γ) : IsCancelSMul Γ ℍ := by
  apply WP.V5.RootedHolonomy.isCancelSMul_of_discrete_no_finite_order Γ
  intro a ha
  obtain ⟨m, hm, hPow⟩ := ha.exists_pow_eq_one
  exact hTF a m hm hPow

/-- The original effective quotient map is a quotient covering for the
same actual deck. -/
theorem nativeSurface_projection_covering (Γ : Subgroup PSL2) [DiscreteTopology Γ]
    (hTF : TorsionFree Γ) :
    IsQuotientCoveringMap (projection (nativeSurfaceGroup Γ hTF)) Γ := by
  let : IsCancelSMul Γ ℍ := nativeAction_free Γ hTF
  change IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Γ ℍ)) Γ
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- Lift actual pointed loops on the native quotient of this very Γ. -/
def nativeSurface_fundamentalGroup (Γ : Subgroup PSL2) [DiscreteTopology Γ]
    (hTF : TorsionFree Γ) (z : ℍ) :
    FundamentalGroup (OrbitSurface (nativeSurfaceGroup Γ hTF))
      (projection (nativeSurfaceGroup Γ hTF) z) ≃* Γ := by
  let : IsCancelSMul (Deck (nativeSurfaceGroup Γ hTF)) ℍ := nativeAction_free Γ hTF
  let reverse : Γᵐᵒᵖ ≃* Γ := {
    toFun := fun γ => γ.unop⁻¹
    invFun := fun γ => MulOpposite.op γ⁻¹
    left_inv := fun γ => by simp
    right_inv := fun γ => by simp
    map_mul' := fun a b => by simp only [MulOpposite.unop_mul, mul_inv_rev] }
  exact ((nativeSurface_projection_covering Γ hTF).fundamentalGroupEquiv ⟨z, rfl⟩).trans reverse

end WP.V5.Stage1.CoherentLift
