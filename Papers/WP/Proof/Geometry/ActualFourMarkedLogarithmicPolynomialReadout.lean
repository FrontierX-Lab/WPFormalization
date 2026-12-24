import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicOriginalProbe
import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicPlaneCoordinates

/-! Evaluating the actual logarithmic graded coordinates in the genuine
marked polynomial charts. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Polynomial
open scoped TensorProduct WP.Geometry.ProjectiveSmoothing
open WP.Geometry.OriginalMarkedCartier

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K] {D : Type} [CommRing D]

private abbrev B := ProjectiveSmoothing.Base K
private abbrev S := markedBaseRing K
private abbrev A := ProjectiveSmoothing.CoordinateRing K
private abbrev T := S K ⊗[B K] A K

private def normalizedConicPolynomialCoordinates (θ : S K →+* D) (b : Bool) (u : D) : Fin 3 → D :=
  if b then ![θ (markedParameter K) * u ^ 2, 1, u]
  else ![1, θ (markedParameter K) * u ^ 2, u]

/-- The actual logarithmic plane map uses the original ground coefficients. -/
theorem originalMarkedPolynomialEvaluation_logGround
    (θ : S K →+* D) (b : Bool) (u : D) (a : K) :
    originalMarkedPolynomialEvaluation K θ b u (markedProjLogGradedMap K (MvPolynomial.C a)) =
      θ (algebraMap K (S K) a) := by
  have h : markedProjLogGradedMap K (MvPolynomial.C a) =
      algebraMap (S K) (T K) (algebraMap K (S K) a) := by
    change MvPolynomial.aeval (markedProjLogCoordinate K)
      (MvPolynomial.map (algebraMap K (S K)) (MvPolynomial.C a)) = _
    rw [MvPolynomial.map_C, MvPolynomial.aeval_C]
  rw [h]
  exact originalMarkedPolynomialEvaluation_ground K θ b u (algebraMap K (S K) a)

/-- The actual projective morphism's degree-one section is the original
signed logarithmic form in the indicated marked chart. -/
theorem originalMarkedPolynomialEvaluation_logCoordinate
    (θ : S K →+* D) (b : Bool) (u : D) (i : Fin 3) :
    let v := normalizedConicPolynomialCoordinates K θ b u
    originalMarkedPolynomialEvaluation K θ b u (markedProjLogCoordinate K i) =
      originalLogResidueValues (θ (markedParameter K)) (v 0) (v 1) (v 2) i := by
  let ζ (j : Fin 3) : T K := 1 ⊗ₜ[B K] ProjectiveSmoothing.variableClass K j
  let v := normalizedConicPolynomialCoordinates K θ b u
  let ψ := originalMarkedPolynomialEvaluation K θ b u
  let t := markedParameter K
  have hv (j : Fin 3) : ψ (ζ j) = v j := by
    cases b
    · exact originalMarkedPolynomialEvaluation_variable K θ false u j
    · exact originalMarkedPolynomialEvaluation_variable K θ true u j
  have hg (r : S K) : ψ (algebraMap (S K) (T K) r) = θ r :=
    originalMarkedPolynomialEvaluation_ground K θ b u r
  change ψ (![ζ 0 + ζ 1 - (t + 1) • ζ 2, ζ 0 - t • ζ 2, ζ 0 - ζ 2] i) = _
  fin_cases i
  · change ψ (ζ 0 + ζ 1 - (t + 1) • ζ 2) = v 0 + v 1 - (θ t + 1) * v 2
    rw [Algebra.smul_def, map_sub, map_add, map_mul, hg, hv, hv, hv, map_add, map_one]
  · change ψ (ζ 0 - t • ζ 2) = v 0 - θ t * v 2
    rw [Algebra.smul_def, map_sub, map_mul, hg, hv, hv]
  · change ψ (ζ 0 - ζ 2) = v 0 - v 2
    rw [map_sub, hv, hv]

end WP.Geometry.GlobalConormal
