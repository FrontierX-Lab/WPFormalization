import Papers.WP.Proof.Spectral.Dense.CuspPenalty.SourceDensePersistence
import Papers.WP.Proof.Spectral.Joint.ActualJointRegularity
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.ActualJointDenseResidual

/-! Theorem 18.3 on the actual WP family. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.DenseCuspZero WP.V5.Stage1.PruningCapScoreComparison
open WP.V5.DenseGeometry WP.RandomGeometry WP.Probability

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "γ₀" => actual_joint_wp_cut_source.2.2.2.1


open WP.V5.Stage1.SupercriticalActualRates WP.V5.Task2.CriticalMoving.Next
open WP.Spectral.RelativeGeodesic WP.V5.DenseShifts WP.V5.DenseCapCount
open WP.V5.Stage1.ActualPointProcessMatching

local notation "P₀" => actualPsiTheory
  (Cutting.actual_boundary_from_three.mpr Sparse.Cubic.geometric_higher)
local notation "R₀" => actual_joint_spectral_regularity

set_option maxHeartbeats 3400000 in
-- The ambient, moduli, and operator indices all reduce through the same WP source.
/-- The dense low spectrum in the persistence window, for every dense sequence. -/
theorem actual_theorem_18_3 (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P₀ n) :
    ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q ∧
      LawConverges (fun g => wpProbability G₀ g (n g))
        (fun g => sourceDenseSpectrumPoint W₀ γ₀ R₀ g (n g)) Q id ∧
      LawConverges (fun g => wpProbability G₀ g (n g))
        (fun g => sourceDenseSpectrumPointAg W₀ γ₀ R₀ g (n g)) Q id ∧
      (∀ t : ℝ, 0 ≤ t →
        Tendsto (fun g => wpProbability G₀ g (n g)
          {X | t < supercriticalScale P₀ g (n g) * sourceActualGap W₀ γ₀ g (n g) X})
          atTop (𝓝 (ENNReal.ofReal (Real.exp (-t^2))))) ∧
      SourceBVCheegerRatioConverges W₀ γ₀ id n ∧
      ∀ r : ℕ,
        LawConverges (fun g => wpProbability G₀ g (n g))
          (fun g X (i : Fin r) =>
            (orderedPoint (sourceDenseSpectrumPoint W₀ γ₀ R₀ g (n g) X) i.val).toReal)
          Q (fun ξ (i : Fin r) => (orderedPoint ξ i.val).toReal) ∧
        LawConverges (fun g => wpProbability G₀ g (n g))
          (fun g X (i : Fin r) =>
            (orderedPoint (sourceDenseSpectrumPointAg W₀ γ₀ R₀ g (n g) X) i.val).toReal)
          Q (fun ξ (i : Fin r) => (orderedPoint ξ i.val).toReal) := by
  obtain ⟨_, _, _, _, C, MI, _⟩ := actual_joint_wp_cut_source
  exact source_dense_persistence_of_graph T₀ AC₀ (actualCanonicalWPCuts I₀ h₀)
    W₀ γ₀ R₀ C MI (actualCanonicalWPRestriction I₀ h₀) n hn hw

end WP.V5.GenuineChildCut
