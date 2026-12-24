import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalTwoCuspCoreBoundary

/-! The unconditioned Appendix G assertion on the fixed physical two-cusp model. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal CompactlySupported Topology
namespace WP.V5.Spectral.SchulzeExact
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.FunnelLongWaist WP.V5.Spectral.FunnelWaistBorel
open WP.V5.Spectral.HeckeIndexTwoProof WP.V5.Stage1.FunnelSmoothFamily
open WP.Geometry.HyperbolicModel ConvexDomain WP.Geometry.HyperbolicCusps
open WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry

/-- In the two-parabolic marking of the paper the unique core boundary is counted once.
The measure sums over the actual unoriented primitive classes, even at repeated lengths. -/
theorem original_two_cusp_decoration (s : Waist) :
    let B := originalTwoCuspCore s
    B.genus = 0 ∧ B.cusps = 2 ∧ B.boundaries = 1 ∧
    (∃ R : BoundaryRealization B, ∃! j, B.curves.length (R.curve j) = s.val) ∧
    originalTwoCuspMeasure s = Measure.sum (fun γ : B.curves.Primitive =>
      Measure.dirac (Real.toNNReal (B.curves.length γ))) := by
  intro B
  obtain ⟨hg, hc, hb, _⟩ := original_two_cusp_core_identification s
  obtain ⟨R, i, hi⟩ := original_two_cusp_boundary_length s
  refine ⟨hg, hc, hb, ⟨R, i, hi, ?_⟩, rfl⟩
  intro j _
  have hu : ∀ n : ℕ, n = 1 → Subsingleton (Fin n) := by
    rintro _ rfl
    infer_instance
  exact (hu B.boundaries hb).elim j i

/-- The original test integral is bounded, continuous at every positive waist, and vanishes
at and beyond twice the support threshold. The closed-window exclusion uses strict inequality. -/
theorem original_pants_decoration_support_continuity (f : C_c(ℝ≥0, ℝ))
    (L : ℝ≥0) (hf : tsupport f ⊆ Iio L) :
    let K (s : Waist) := Measure.sum (fun γ : (originalTwoCuspCore s).curves.Primitive =>
      Measure.dirac (Real.toNNReal ((originalTwoCuspCore s).curves.length γ)))
    let F (s : Waist) := ∫ x, f x ∂K s
    Continuous F ∧ (∃ B : ℝ, ∀ s, |F s| ≤ B) ∧
    (∀ s, 2 * (L : ℝ) ≤ s.val → F s = 0) ∧
    ∀ s, 2 * (L : ℝ) < s.val → K s (Iic L) = 0 :=
  original_two_cusp_spectrum_continuity f L hf

end WP.V5.Spectral.SchulzeExact
