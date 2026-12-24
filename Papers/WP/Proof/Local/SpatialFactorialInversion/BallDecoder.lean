import Papers.WP.Proof.Local.PrimitiveRecovery.Decoder
import Papers.WP.Proof.Local.FullWindowProjective.PrimitiveDecoder
import Papers.WP.Proof.Local.BallBorel.MeasuredBall

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped NNReal Classical
namespace WP.V5.Local.SpatialInversion
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.BallBorel WP.V5.Local.Statements WP.V5.Local.WindowGroup
open WP.V5.Local.WindowProjective WP.V5.MeasuredGeometry

/-- Invalid configurations receive zero; every actual primitive configuration
is proved valid before any original-source identity is asserted. -/
def primitiveBallDecoder (C : QuotientClassicalGeometry) (r : ℝ≥0)
    (F : CompactGHP → ℝ) (q : Configuration PSL2) : ℝ :=
  if h : ValidGenerated q then F (quotientBall C (generatedSurface ⟨q,h⟩) r) else 0

theorem measurable_primitiveBallDecoder (C : QuotientClassicalGeometry) (r : ℝ≥0)
    (F : CompactGHP → ℝ) (hF : Measurable F) : Measurable (primitiveBallDecoder C r F) := by
  let := ClassicalTopology.secondCountableSubgroupState
  have hg : Measurable (fun q : GoodConfiguration => F (quotientBall C (generatedSurface q) r)) :=
    hF.comp ((measurable_quotientBall C r).comp measurable_generatedSurface)
  exact hg.dite measurable_const measurableSet_goodConfiguration

theorem primitiveBallDecoder_actual (C : QuotientClassicalGeometry) (r : ℝ≥0)
    (F : CompactGHP → ℝ) (Γ : SurfaceGroup) (N : ℕ) (hN : 4*(r : ℝ)≤(N : ℝ)) :
    primitiveBallDecoder C r F (primitiveConfigurationExact Γ (N : ℝ))=F (quotientBall C Γ r) := by
  let q := primitiveConfigurationExact Γ (N : ℝ)
  have hq : ValidGenerated q := primitiveConfiguration_valid Γ (N : ℝ)
    (finite_primitiveWindow Γ.val.group (N : ℝ))
  rw [primitiveBallDecoder,dite_eq_left hq]
  congr 1
  have hle : (generatedSurface ⟨q,hq⟩).val.group ≤ Γ.val.group :=
    generated_primitive_le Γ (N : ℝ) (finite_primitiveWindow Γ.val.group (N : ℝ))
  apply quotientBall_eq_of_short_translations C (generatedSurface ⟨q,hq⟩) Γ hle r
  intro a ha hd
  have hwin : actualFullWindow (generatedSurface ⟨q,hq⟩) N=actualFullWindow Γ N := by
    have hh := primitive_decoder_recovers_actual_window Γ N
    change primitiveFullDecoder N q=actualFullWindow Γ N at hh
    rw [primitiveFullDecoder,dite_eq_left hq] at hh
    exact hh
  have ham : a∈(actualFullWindow Γ N).atoms :=
    (mem_actualFullWindow Γ N a).mpr ⟨ha,hd.trans hN⟩
  rw [←hwin] at ham
  exact ((mem_actualFullWindow (generatedSurface ⟨q,hq⟩) N a).mp ham).1

theorem abs_primitiveBallDecoder_le (C : QuotientClassicalGeometry) (r : ℝ≥0)
    (F : CompactGHP → ℝ) (M : ℝ) (hM : ∀ b, |F b|≤M) (q : Configuration PSL2) :
    |primitiveBallDecoder C r F q|≤|M| := by
  unfold primitiveBallDecoder
  split_ifs with h
  · exact (hM _).trans (le_abs_self M)
  · simpa only [abs_zero] using abs_nonneg M

/-- Actual bounded Borel configuration observable used in finite inversion. -/
def primitiveBallObservable (C : QuotientClassicalGeometry) (r : ℝ≥0)
    (F : CompactGHP → ℝ) (hF : Measurable F) (hb : ∃ M : ℝ, ∀ b, |F b|≤M) :
    BoundedBorelObservable (α := PSL2) where
  toFun := primitiveBallDecoder C r F
  measurable := measurable_primitiveBallDecoder C r F hF
  bounded := by
    obtain ⟨M,hM⟩ := hb
    exact ⟨|M|,abs_primitiveBallDecoder_le C r F M hM⟩

end WP.V5.Local.SpatialInversion
