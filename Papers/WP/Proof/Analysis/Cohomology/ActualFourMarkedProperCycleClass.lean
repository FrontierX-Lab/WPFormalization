import Papers.WP.Proof.Analysis.Cohomology.ActualFourMarkedPsiPairing
import Papers.WP.Proof.Geometry.ActualFourMarkedLogNodePushforward

/-! The real cycle class of the actual pushed node in the original
compactified four-marked parameter line. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry
open WP.AlgebraicGeometry
open WP.Geometry.GlobalConormal WP.Geometry.GlobalFourMarked
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveZeroMarkedPoints

namespace WP.Geometry.MarkedFubiniStudy

open ProjectiveRealCohomology ProjectiveCohomologyComputation

local instance baseProper : IsProper (lineStructureMorphism ℂ) :=
  ProjectiveLineRigidity.lineStructure_proper ℂ

local instance projectionProper : IsProper (projection ℂ) :=
  projection_proper ℂ

/-- The original compact projective line takes the degree of a closed
zero-cycle to its normalized real cohomology class. -/
def actualFourMarkedProperCycleRealClass :
    AlgebraicCycle (projectiveLine ℂ) ℤ →+ RealProjectiveCohomology where
  toFun z := (actualProperCycleDegree (lineStructureMorphism ℂ) z : ℝ) •
    realProjectiveDGA.evenToTotal realCurvatureClass
  map_zero' := by simp
  map_add' x y := by simp only [map_add, Int.cast_add, add_smul]

/-- The ordinary real de Rham pairing of the cycle class is its actual degree. -/
theorem actualFourMarkedProperCycleRealClass_integral
    (z : AlgebraicCycle (projectiveLine ℂ) ℤ) :
    realTotalPairing (actualFourMarkedProperCycleRealClass z) =
      (actualProperCycleDegree (lineStructureMorphism ℂ) z : ℝ) := by
  change realTotalPairing ((actualProperCycleDegree (lineStructureMorphism ℂ) z : ℝ) •
    realProjectiveDGA.evenToTotal realCurvatureClass) = _
  rw [map_smul, realTotalPairing_curvature, smul_eq_mul, mul_one]

/-- The real class obtained from pushing the actual closed node in the original family. -/
def actualFourMarkedProjectedLogNodeClass : RealProjectiveCohomology :=
  actualFourMarkedProperCycleRealClass
    (actualProperCyclePushforward (projection ℂ) (globalFourMarkedLogNodeCycle ℂ))

theorem actualFourMarkedProjectedLogNodeClass_affineZero :
    actualFourMarkedProjectedLogNodeClass =
      actualFourMarkedProperCycleRealClass
        (actualFiniteClosedSubschemeCycle (affinePoint ℂ 0) (lineStructureMorphism ℂ)) := by
  exact congrArg actualFourMarkedProperCycleRealClass
    (globalFourMarkedLogNodeCycle_pushforward ℂ)

theorem actualFourMarkedProjectedLogNodeClass_eq_psi (j : Fin 4) :
    actualFourMarkedProjectedLogNodeClass = actualFourMarkedPsiClass j := by
  change (actualProperCycleDegree (lineStructureMorphism ℂ)
    (actualProperCyclePushforward (projection ℂ) (globalFourMarkedLogNodeCycle ℂ)) : ℝ) •
      realProjectiveDGA.evenToTotal realCurvatureClass = actualFourMarkedPsiClass j
  simp only [globalFourMarkedLogNodeCycle_projection_degree, Int.cast_one, one_smul,
    actualFourMarkedPsiClass, actualFourMarkedPsiCycle_eq, realCurvatureClass]

theorem actualFourMarkedProjectedLogNodeClass_integral :
    realTotalPairing actualFourMarkedProjectedLogNodeClass = 1 :=
  (congrArg realTotalPairing (actualFourMarkedProjectedLogNodeClass_eq_psi 0)).trans
    (actualFourMarkedPsi_pairing 0)

end WP.Geometry.MarkedFubiniStudy
