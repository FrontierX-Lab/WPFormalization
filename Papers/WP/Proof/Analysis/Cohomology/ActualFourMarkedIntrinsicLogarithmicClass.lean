import Papers.WP.Proof.Geometry.ActualFourMarkedIntrinsicLogarithmicCycle
import Papers.WP.Proof.Analysis.Cohomology.ActualFourMarkedProperCycleClass

/-! The finite cycle of the actual two stable logarithmic sections gives
its proper real class on the original four-marked parameter curve. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry
open WP.AlgebraicGeometry WP.Geometry.GlobalConormal WP.Geometry.GlobalFourMarked
open WP.Geometry.ProjectiveNodeComponents

namespace WP.Geometry.MarkedFubiniStudy

open ProjectiveRealCohomology ProjectiveCohomologyComputation

local instance intrinsicLogarithmicProjectionProper : IsProper (projection ℂ) := projection_proper ℂ

/-- The real cycle class of the proper pushforward of the two actual
stable logarithmic equations. -/
def actualFourMarkedIntrinsicLogarithmicClass : RealProjectiveCohomology :=
  actualFourMarkedProperCycleRealClass (actualProperCyclePushforward (projection ℂ)
    (actualFourMarkedIntrinsicLogarithmicCycle ℂ))

/-- The actual stable logarithmic intersection gives the original
cotangent class at each of the four markings. -/
theorem actualFourMarkedIntrinsicLogarithmicClass_eq_psi (i : Fin 4) :
    actualFourMarkedIntrinsicLogarithmicClass = actualFourMarkedPsiClass i := by
  rw [actualFourMarkedIntrinsicLogarithmicClass, actualFourMarkedIntrinsicLogarithmicCycle_eq_node]
  exact actualFourMarkedProjectedLogNodeClass_eq_psi i

/-- The actual pushed logarithmic class has real pairing one on the
original parameter curve. -/
theorem actualFourMarkedIntrinsicLogarithmicClass_pairing :
    realTotalPairing actualFourMarkedIntrinsicLogarithmicClass = 1 :=
  (congrArg realTotalPairing (actualFourMarkedIntrinsicLogarithmicClass_eq_psi 0)).trans
    (actualFourMarkedPsi_pairing 0)

/-- The squared length terms use the original cotangent class at each
mark, on the same proper curve as the actual logarithmic cut. -/
theorem actualFourMarkedIntrinsicLogarithmicClass_shifted (L : Fin 4 → ℝ) :
    realTotalPairing ((2 * Real.pi ^ 2) • actualFourMarkedIntrinsicLogarithmicClass +
      ∑ i, (L i ^ 2 / 2) • actualFourMarkedPsiClass i) =
        2 * Real.pi ^ 2 + ∑ i, L i ^ 2 / 2 := by
  simp only [map_add, map_sum, map_smul, actualFourMarkedIntrinsicLogarithmicClass_pairing,
    actualFourMarkedPsi_pairing, smul_eq_mul, mul_one]

end WP.Geometry.MarkedFubiniStudy
