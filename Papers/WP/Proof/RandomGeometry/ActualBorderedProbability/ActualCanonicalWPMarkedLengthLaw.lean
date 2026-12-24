import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPBorderedSlices
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualOrbitPhysicalLengthWindow
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualPhysicalLengthWindowExhaustion
import Papers.WP.Proof.External.GenuineMarkedLengthCut
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceLengthIntegral

/-! The actual ordered cut catalogue on the canonical original WP family
satisfies the original exact length law on that same unnormalized measure. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutClassical WP.V5.Stage1.TrueCutRecording

variable {Ψ : PsiTheory} (I : IntersectionRealization.{0} Ψ)
  (h : ∀ (g n : ℕ) (L : Fin n → ℝ), Stable g n → (∀ i, 0 ≤ L i) →
    let D := I.classes g n
    (actualWPModuliMeasure g n L univ).toReal =
      D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ dimension g n) /
        (dimension g n).factorial)

local notation "G" => actualWeilPeterssonGeometryOfCohomologicalComparison I h
local notation "H" => actualHyperbolicCurveGeometryOfCohomologicalComparison I h
local notation "A" => actualWPAmbientRealizationOfCohomologicalComparison I h
local notation "hc" => actual_wp_ambient_complete_of_cohomological_comparison I h
local notation "W₀" => actualCanonicalPositiveWPSource I h
local notation "T₀" => actualCanonicalWPMulticurveTopology I h
local notation "AC" => actual_canonical_WP_ambient_curve_compatibility I h

private theorem actual_canonical_orbitSum_eq_physical_window {g n r : ℕ}
    (st : Stable g n) (o : (T₀).Orbit g n r) (F : (Fin r → ℝ) → ℝ≥0∞) (N : ℕ) :
    (T₀).orbitSum o (orderedLengthWindowTest F N) =
      trueShapeLengthSum A hc (actualCanonicalWPWindowCuspLabels I h g n st) ((T₀).cut o) N F := by
  funext x
  exact actual_orbitSum_eq_physical_window AC o
    (actualCanonicalWPWindowCuspLabels I h g n st) x N
      (actual_canonical_WP_window_descriptor_iff_orbit I h st o x) F

set_option maxHeartbeats 1000000 in
-- The exact measured original atlas, child volume law and cut incidence are dependent.
/-- The original canonical WP measure with its own actual curves and
ordered cut types satisfies unrestricted Mirzakhani integration. -/
theorem actual_canonical_WP_mirzakhaniIntegration : MirzakhaniIntegration G H T₀ := by
  obtain ⟨J,_⟩ := exists_actual_canonical_positive_WP_bordered_slices I h
  refine actual_mirzakhaniIntegration_of_length_windows T₀ ?_ ?_
  · intro g n r o F hF N
    by_cases st : Stable g n
    · rw [actual_canonical_orbitSum_eq_physical_window I h st o F N]
      let S := (W₀).typeData g n st
      let l := surfaceLift S.reference.val
      let : DiscreteTopology l.group := lift_discrete (Deck S.reference.val) l
      let : IsCancelSMul (Deck S.reference.val) ℍ :=
        native_free_of_torsionFree (Deck S.reference.val) S.reference.val.property.2
      let : IsCancelSMul l.group ℍ := lift_free (Deck S.reference.val) l
      obtain ⟨_,_,_,hMeas,_⟩ := exists_original_reference_cover_shape_length_integral
        A hc W₀ st J l (actualCanonicalWPWindowCuspLabels I h g n st)
        (actual_canonical_WP_window_source_labels I h g n st)
        ((T₀).cut o) ((T₀).cut_stable o) ((T₀).cut_connected o) ((T₀).cut_euler o) N F hF
      exact hMeas
    · let hEmptySpace : IsEmpty ((G).Moduli g n (fun _ => 0)) :=
        actualWPModuli_isEmpty_of_not_stable g n (fun _ => 0) st
      intro s _
      have hEmpty : ((T₀).orbitSum o (orderedLengthWindowTest F N)) ⁻¹' s = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x => (hEmptySpace.false x).elim
      rw [hEmpty]
      exact MeasurableSet.empty
  · intro g n r o st h11 h20 F hF N
    rw [actual_canonical_orbitSum_eq_physical_window I h st o F N]
    obtain ⟨_,hInt⟩ := genuine_marked_length_cut A hc W₀ J
      (actualCanonicalWPWindowCuspLabels I h g n st) st
      (actual_canonical_WP_window_source_labels I h g n st) h11 h20 r ((T₀).cut o)
      ((T₀).cut_stable o) ((T₀).cut_connected o) ((T₀).cut_euler o) N F hF
    exact hInt

end WP.V5.GenuineChildCut
