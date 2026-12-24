import Papers.WP.Proof.Geometry.Classical.CompactTestGaussGreen
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Topology.Constructions

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
namespace WP.V5.Stage1.PositiveBuffer

/-- Genuine compact-buffer localization of the approved Euclidean theorem.
Only frontier length INSIDE Omega is needed. Artificial buffer boundary is
removed because the actual test and its derivative vanish there. -/
theorem compact_test_localized
    (Omega E U : Set ℂ) (hE : MeasurableSet E) (hU : IsOpen U)
    (hcompact : IsCompact (closure U)) (hinside : closure U ⊆ Omega)
    (hfront : ∀ K : Set ℂ, IsCompact K → K ⊆ Omega →
      (Measure.hausdorffMeasure 1 : Measure ℂ) (frontier E ∩ K) ≠ ⊤)
    (hbuf : (Measure.hausdorffMeasure 1 : Measure ℂ) (frontier U) ≠ ⊤)
    (F : ℂ → ℂ) (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F)
    (hsupport : tsupport F ⊆ U) :
    IntegrableOn (fun z : ℂ => (fderiv ℝ F z 1).re + (fderiv ℝ F z Complex.I).im) E ∧
      IntegrableOn (fun z : ℂ => ‖F z‖) (frontier E)
        (Measure.hausdorffMeasure 1 : Measure ℂ) ∧
      |∫ z in E, (fderiv ℝ F z 1).re + (fderiv ℝ F z Complex.I).im| ≤
        ∫ z in frontier E, ‖F z‖ ∂(Measure.hausdorffMeasure 1 : Measure ℂ) := by
  let D : ℂ → ℝ := fun z => (fderiv ℝ F z 1).re + (fderiv ℝ F z Complex.I).im
  have hE' : MeasurableSet (E ∩ U) := hE.inter hU.measurableSet
  have hf0 : ∀ z : ℂ, z ∉ U → F z = 0 := by
    intro z hz
    exact image_eq_zero_of_notMem_tsupport (fun h => hz (hsupport h))
  have hd0 : ∀ z : ℂ, z ∉ U → D z = 0 := by
    intro z hz
    have hn : z ∉ tsupport F := fun h => hz (hsupport h)
    dsimp [D]
    rw [fderiv_of_notMem_tsupport ℝ hn]
    simp
  have hinter : frontier (E ∩ U) ⊆ (frontier E ∩ closure U) ∪ frontier U := by
    intro z hz
    rcases frontier_inter_subset E U hz with h | h
    · exact Or.inl h
    · exact Or.inr h.2
  have hfinit : (Measure.hausdorffMeasure 1 : Measure ℂ) (frontier (E ∩ U)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfront (closure U) hcompact hinside, hbuf⟩)
      ((measure_mono hinter).trans (measure_union_le _ _))
  have hgg := WP.Geometry.Classical.compact_test_divergence_boundary_bound (E ∩ U) hE'
    (fun K _ => ne_top_of_le_ne_top hfinit (measure_mono inter_subset_left)) F hF hFc
  change IntegrableOn D (E ∩ U) ∧ _ at hgg
  have hDi : (E ∩ U).indicator D = E.indicator D := by
    funext z
    by_cases hz : z ∈ U
    · by_cases he : z ∈ E <;> simp [hz, he]
    · simp [Set.indicator, hz, hd0 z hz]
  have hBi : (frontier (E ∩ U)).indicator (fun z => ‖F z‖) =
      (frontier E).indicator (fun z => ‖F z‖) := by
    funext z
    by_cases hz : z ∈ U
    · have he : (z ∈ frontier (E ∩ U)) ↔ z ∈ frontier E := by
        have h := congrArg (fun A : Set ℂ => z ∈ A) (frontier_inter_open_inter (s := E) hU)
        apply Iff.of_eq
        simpa only [mem_inter_iff, hz, and_true] using h
      by_cases hx : z ∈ frontier E <;> simp [Set.indicator, he, hx]
    · simp [Set.indicator, hf0 z hz]
  have hDint : IntegrableOn D E := by
    apply (integrable_indicator_iff hE).mp
    rw [← hDi]
    exact (integrable_indicator_iff hE').mpr hgg.1
  have hBint : IntegrableOn (fun z : ℂ => ‖F z‖) (frontier E)
      (Measure.hausdorffMeasure 1 : Measure ℂ) := by
    apply (integrable_indicator_iff isClosed_frontier.measurableSet).mp
    rw [← hBi]
    exact (integrable_indicator_iff isClosed_frontier.measurableSet).mpr hgg.2.1
  have hiD : (∫ z in E, D z) = ∫ z in E ∩ U, D z := by
    rw [← integral_indicator hE, ← integral_indicator hE', hDi]
  have hiB : (∫ z in frontier E, ‖F z‖ ∂(Measure.hausdorffMeasure 1 : Measure ℂ)) =
      ∫ z in frontier (E ∩ U), ‖F z‖ ∂(Measure.hausdorffMeasure 1 : Measure ℂ) := by
    rw [← integral_indicator isClosed_frontier.measurableSet,
      ← integral_indicator isClosed_frontier.measurableSet, hBi]
  exact ⟨hDint, hBint, by change |∫ z in E, D z| ≤ _; rw [hiD, hiB]; exact hgg.2.2⟩

end WP.V5.Stage1.PositiveBuffer
