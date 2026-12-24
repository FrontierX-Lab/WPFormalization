import Papers.WP.Proof.Spectral.Dense.CuspPenalty.ActualDensePersistence

/-! Joint comparison with the first cap on the fixed Weil–Petersson sample. -/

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
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀


open WP.V5.EndpointWaists WP.V5.EndpointCuts

set_option maxHeartbeats 3400000 in
-- The common source identifies the cap, gap and perimeter observables.
/-- The two scaled errors relative to the first all-mark cap vanish jointly. -/
theorem actual_dense_gap_and_BV_match_first_cap
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P₀ n)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun g => wpProbability G₀ g (n g)
      {X | let cap := (orderedPoint (originalCapScorePoint H₀ X univ) 0).toReal
        δ < max |(physicalP * denseS P₀ g (n g)) * sourceActualGap W₀ γ₀ g (n g) X - cap|
          |(2 * Real.pi * denseS P₀ g (n g)) * (sourceActualBVCheeger W₀ g (n g) X).toReal - cap|})
      atTop (𝓝 0) := by
  obtain ⟨Q, hQ, _⟩ := actual_theorem_18_3 n hn hw
  obtain ⟨_, _, _, _, C, MI, _⟩ := actual_joint_wp_cut_source
  exact source_dense_gap_and_BV_cheeger_match_first_cap_of_finite_cut_m1
    T₀ AC₀ (actualCanonicalWPCuts I₀ h₀) W₀ γ₀ actual_joint_spectral_regularity
    C MI (actualCanonicalWPRestriction I₀ h₀)
    (sourceFiniteCutM1_actual A₀ T₀ AC₀) (sourceBVCheegerLowerComparison_actual W₀)
    n hn hw Q hQ δ hδ

end WP.V5.GenuineChildCut
