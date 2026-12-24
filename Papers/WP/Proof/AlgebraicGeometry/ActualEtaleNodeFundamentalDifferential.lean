import Papers.WP.Proof.AlgebraicGeometry.ActualNodeFundamentalDifferential
import Mathlib.RingTheory.Etale.Kaehler

/-! The actual fundamental class on every étale chart of the original nodal equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

open KaehlerDifferential WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable (R : Type) [CommRing R] (a : R)

private abbrev A := NodeTensor.CoordinateRing R a
private abbrev E := actualUniversalNodeNativeAdjunction R a

local instance etaleNodeBaseCommRing : CommRing (A R a) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing R a))

private abbrev x : A R a := Ideal.Quotient.mk (NodeTensor.equationIdeal R a) (innerX R)
private abbrev y : A R a := Ideal.Quotient.mk (NodeTensor.equationIdeal R a) (outerY R)

variable (B : Type) [CommRing B] [Algebra R B] [hAB : Algebra (A R a) B]
  [IsScalarTower R (A R a) B] [Algebra.FormallyEtale (A R a) B]

/-- The Kähler module of the actual étale chart maps to the base-changed
native adjunction line under the genuine étale differential equivalence. -/
def actualEtaleNodeFundamentalDifferential :
    letI := actualUniversalNodeNativeAdjunctionModule R a
    Ω[B⁄R] →ₗ[B] B ⊗[A R a] E R a := by
  letI := actualUniversalNodeNativeAdjunctionModule R a
  exact (TensorProduct.AlgebraTensorModule.lTensor B B (actualNodeFundamentalDifferential R a)).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R (A R a) B).symm.toLinearMap

/-- The actual étale chart's map on relative differentials is the native
original map on every element of the original coordinate ring. -/
theorem actualEtaleNodeFundamentalDifferential_D (z : A R a) :
    letI := actualUniversalNodeNativeAdjunctionModule R a
    actualEtaleNodeFundamentalDifferential R a B (D R B (hAB.algebraMap z)) =
      (1 : B) ⊗ₜ[A R a] actualNodeFundamentalDifferential R a (D R (A R a) z) := by
  let : Module (A R a) (E R a) := actualUniversalNodeNativeAdjunctionModule R a
  rw [actualEtaleNodeFundamentalDifferential, LinearMap.comp_apply, LinearEquiv.coe_coe,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    TensorProduct.AlgebraTensorModule.lTensor_tmul]

/-- The two ordered coordinate readouts of the actual étale chart have the
canonical relative adjunction signs. -/
theorem actualEtaleNodeFundamentalDifferential_coordinates :
    letI := actualUniversalNodeNativeAdjunctionModule R a
    actualEtaleNodeFundamentalDifferential R a B (D R B (hAB.algebraMap (x R a))) =
      (1 : B) ⊗ₜ[A R a] actualUniversalNodeNativeAdjunctionFrame R a (x R a) ∧
    actualEtaleNodeFundamentalDifferential R a B (D R B (hAB.algebraMap (y R a))) =
      (1 : B) ⊗ₜ[A R a] actualUniversalNodeNativeAdjunctionFrame R a (-y R a) := by
  let : Module (A R a) (E R a) := actualUniversalNodeNativeAdjunctionModule R a
  constructor
  · rw [actualEtaleNodeFundamentalDifferential_D, actualNodeFundamentalDifferential_D_X]
  · rw [actualEtaleNodeFundamentalDifferential_D, actualNodeFundamentalDifferential_D_Y]

end WP.AlgebraicGeometry.UniversalSmoothing
