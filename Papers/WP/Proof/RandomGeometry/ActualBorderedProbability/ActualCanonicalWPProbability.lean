import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCurveGeometry
import Papers.WP.Proof.Local.AreaRootedClasses.Law
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalFiniteWPOrbifold

/-! Normalization and the area-rooted laws of the same canonical original
WP family, using the source geometry of its actual hyperbolic curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.GenuineChildCut

open WP WP.External
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SurfaceRooting WP.V5.Local.AreaRootedClasses
open WP.V5.Local.BorderedWP (orbifoldMeasureCharts_image_pos)
open WP.V5.Stage1.NativeQuotient

/-- Every stable canonical WP slice has positive mass in its exact physical
orbifold measure, including the all-cusp slice used for the rooted laws. -/
theorem actual_wp_moduli_measure_pos (g n : ℕ) (L : Fin n → ℝ)
    (st : Stable g n) (hL : ∀ i, 0 ≤ L i) : 0 < actualWPModuliMeasure g n L univ := by
  obtain ⟨O⟩ := actualWPStableMeasure_orbifold g n st L hL
  have hPos : 0 < actualWPStableMeasure g n st L hL univ :=
    (orbifoldMeasureCharts_image_pos O 0).trans_le (measure_mono (subset_univ _))
  rwa [← map_actualWPStableModuliEquiv g n L st hL,
    Measure.map_apply (actualWPStableModuliEquiv g n L st hL).measurable MeasurableSet.univ,
    preimage_univ] at hPos

variable {Ψ : PsiTheory} (I : IntersectionRealization.{0} Ψ)
  (h : ∀ (g n : ℕ) (L : Fin n → ℝ), Stable g n → (∀ i, 0 ≤ L i) →
    let D := I.classes g n
    (actualWPModuliMeasure g n L univ).toReal =
      D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ dimension g n) /
        (dimension g n).factorial)

local notation "G" => actualWeilPeterssonGeometryOfCohomologicalComparison I h
local notation "B" => actual_wp_source_bundle_of_cohomological_comparison I h

/-- The probability on the canonical original cofinite WP space, its
physical area-and-angle rooting and the whole measured pointed quotient
are probability measures built from the same source. -/
theorem actual_canonical_WP_probability_and_rooted_laws (g n : ℕ) (st : Stable g n) :
    IsProbabilityMeasure (wpProbability G g n) ∧
    IsProbabilityMeasure (surfaceRootedWPLaw B g n st) ∧
    IsProbabilityMeasure (wpGHPLaw quotientClassicalGeometry B g n st) := by
  have hPos : (G).wpMeasure g n (fun _ => 0) univ ≠ 0 :=
    (actual_wp_moduli_measure_pos g n (fun _ => 0) st (fun _ => le_rfl)).ne'
  exact ⟨wpProbability_isProbabilityMeasure G g n st hPos,
    surfaceRootedWPLaw_isProbability B g n st hPos,
    wpGHPLaw_isProbability quotientClassicalGeometry B g n st hPos⟩

end WP.V5.GenuineChildCut
