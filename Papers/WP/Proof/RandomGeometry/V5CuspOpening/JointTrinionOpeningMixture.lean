import Papers.WP.Proof.RandomGeometry.ActualOpeningFold
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.TrinionOpeningMixture

/-! The opening mixture for any length on the actual joint three-ended sphere. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose

namespace WP.V5.CuspOpening

open MeasureTheory WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.BC.FiniteForestGeometry
open WP.V5.DenseGeometry WP.External.HyperbolicPacking
open scoped ENNReal

set_option maxHeartbeats 2400000 in
-- Unfolding the common WP geometry and the marked trinion fibre needs the larger budget.
/-- Formula (O.1) on the original labelled WP trinion. The input code is
the one from the actual finite dictionary with the prescribed new leaf. -/
theorem joint_trinion_opening_mixture (L : ℝ) (hL : 0 ≤ L) :
    let hs : WP.Stable 0 3 := by unfold WP.Stable; omega
    let D := actualFiniteWPDictionary (N := 1) ((W₀).typeData 0 3 hs)
    let p := cuspVolume G₀ 0 3 / wpVolume G₀ 0 3 (oneBoundaryLengths 3 L)
    ∃ decode : PositiveOpeningCode 1 → (G₀).Moduli 0 3 (oneBoundaryLengths 3 L),
      Measurable decode ∧
      Measure.map decode (positiveOpeningMeasure 1 L) =
        (G₀).wpMeasure 0 3 (oneBoundaryLengths 3 L) ∧
      (∃ R : Measure ((G₀).Moduli 0 3 (oneBoundaryLengths 3 L)), IsProbabilityMeasure R ∧
        oneBoundaryWPProbability G₀ 3 L =
          ENNReal.ofReal p • Measure.map (openActualWPCusp D decode) (wpProbability G₀ 0 3) +
            ENNReal.ofReal (1 - p) • R) ∧
      0 ≤ 1 - p ∧ 1 - p ≤ L ^ 2 / 16 := by
  intro hs D p
  obtain ⟨decode,hm,_,hwp⟩ := trinion_positive_chart_pushforward
    ((J₀).typeSource 0 3 hs) hL
  exact ⟨decode,hm,hwp,
    actual_wp_opening_probability_mixture_quadratic D (by decide) hL decode hm hwp⟩

end WP.V5.CuspOpening
