import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodeDifferentialFrame

/-! The same original relative differential detects morphisms from the
native node line to any framed cover line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open KaehlerDifferential TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable {R C B : Type} [CommRing R] [CommRing C] [CommRing B] [Algebra R B]

private abbrev N (a : C) := NodeTensor.CoordinateRing C a
local instance actualAffineNodeUniqueRing (a : C) : CommRing (N a) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing C a))

/-- Two possible maps from the genuine node line to a framed cover line
agree if they give the same original relative fundamental differential. -/
theorem actualAffineNodeDifferentialFrame_comp_injective
    (c : ActualAffineRelativeNodeChartMaps R C B) {M : Type} [AddCommGroup M] [Module B M]
    (targetFrame : B ≃ₗ[B] M) :
    Function.Injective (fun f : B →ₗ[B] M => f.comp (actualAffineNodeDifferentialFrame c)) := by
  intro f g h
  let := c.coefficient.toAlgebra
  let := c.coordinate.toAlgebra
  let : Algebra C B := (c.coordinate.comp (algebraMap C (N c.smoothing))).toAlgebra
  let : IsScalarTower R C B := IsScalarTower.of_algebraMap_eq' c.ground_eq.symm
  let : IsScalarTower C (N c.smoothing) B := IsScalarTower.of_algebraMap_eq' rfl
  let := c.coefficient_etale.toAlgebra
  let := c.coordinate_etale.toAlgebra
  let := actualUniversalNodeNativeAdjunctionModule C c.smoothing
  let frame := actualEtaleNodeAdjunctionFrame C c.smoothing B
  let κ := actualEtaleCoefficientDifferentialIso R C B
  let μ := actualEtaleNodeFundamentalDifferential C c.smoothing B
  have hc : (f.comp frame.symm.toLinearMap).comp μ = (g.comp frame.symm.toLinearMap).comp μ := by
    apply LinearMap.ext
    intro v
    have hv := DFunLike.congr_fun h (κ.symm v)
    change f (frame.symm (μ (κ (κ.symm v)))) = g (frame.symm (μ (κ (κ.symm v)))) at hv
    rw [LinearEquiv.apply_symm_apply] at hv
    exact hv
  have he := actualEtaleNodeAdjunctionComparison_unique C c.smoothing B targetFrame _ _ hc
  apply LinearMap.ext
  intro b
  have h₀ := DFunLike.congr_fun he (frame b)
  change f (frame.symm (frame b)) = g (frame.symm (frame b)) at h₀
  rwa [LinearEquiv.symm_apply_apply] at h₀

end WP.AlgebraicGeometry.UniversalSmoothing
