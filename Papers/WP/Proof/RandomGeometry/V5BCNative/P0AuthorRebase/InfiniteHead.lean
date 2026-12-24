import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.InfiniteLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.FiniteLaw

/-! Testing the actual full head and its entire future for either orientation. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.P0AuthorRebase

open Common Common.Followup RootCone SourceTail MeasureTheory ProbabilityTheory Set
open WP.V5.Brownian.TerminalDictionary
open scoped ENNReal

private def headTest (A : Trajectory → ℝ≥0∞) (s : SpineStep) :=
  ∫⁻ v, A v ∂consKernel canonicalSpineSource s

private theorem measurable_headTest {A : Trajectory → ℝ≥0∞} (hA : Measurable A) :
    Measurable (headTest A) :=
  (Measure.measurable_lintegral hA).comp (consKernel canonicalSpineSource).measurable

def angleTest (A : Trajectory → ℝ≥0∞) (b : Bool) (z : Angle) :=
  ∫⁻ t, headTest A (b,z,t) ∂criticalTreeMeasure z.1

theorem measurable_angleTest {A : Trajectory → ℝ≥0∞} (hA : Measurable A) (b : Bool) :
    Measurable (angleTest A b) := by
  have hb : Measurable (fun p : Angle × FiniteTree => headTest A (b,p)) :=
    (measurable_headTest hA).comp measurable_prodMk_left
  have hm := (Measure.measurable_lintegral hb).comp measurable_attachSideTree
  convert hm using 1
  funext z
  symm
  exact lintegral_map hb (measurable_const.prodMk measurable_id)

theorem infinite_head (θ : SpineType) {A : Trajectory → ℝ≥0∞} (hA : Measurable A) :
    (∫⁻ v, A v ∂infiniteLaw θ.val) =
      ENNReal.ofReal (H θ.val) *
        ((∫⁻ z, angleTest A false z ∂splitAngleMeasure θ.val) +
          (∫⁻ z, angleTest A true z ∂splitAngleMeasure θ.val)) := by
  rw [infiniteLaw_eq θ (canonicalSpineSource θ), lintegral_smul_measure,
    source_head_disintegration canonicalSpineSource θ (canonicalSpineSource θ),
    Measure.lintegral_bind (consKernel canonicalSpineSource).measurable.aemeasurable
      hA.aemeasurable]
  have hG := measurable_headTest hA
  congr 1
  change (∫⁻ s, headTest A s ∂spineStepMeasure θ.val) = _
  rw [spineStepMeasure, Measure.prod_def,
    Measure.lintegral_bind (measurable_of_countable _).aemeasurable hG.aemeasurable]
  have he : (∫⁻ b : Bool, ∫⁻ z, angleTest A b z ∂splitAngleMeasure θ.val ∂Measure.count) =
      (∫⁻ z, angleTest A false z ∂splitAngleMeasure θ.val) +
        (∫⁻ z, angleTest A true z ∂splitAngleMeasure θ.val) := by
    rw [lintegral_count, tsum_fintype, Fintype.sum_bool, add_comm]
  rw [← he]
  apply lintegral_congr
  intro b
  have hb : Measurable (Prod.mk b : (Angle × FiniteTree) → SpineStep) :=
    measurable_prodMk_left
  have hGb : Measurable (fun q : Angle × FiniteTree => headTest A (b,q)) := hG.comp hb
  rw [lintegral_map hG hb,
    Measure.lintegral_bind measurable_attachSideTree.aemeasurable hGb.aemeasurable]
  apply lintegral_congr
  intro z
  exact lintegral_map hGb (measurable_const.prodMk measurable_id)

/-- The pair is stored as (finite type, infinite type), regardless of orientation. -/
def branchTest (A : Trajectory → ℝ≥0∞) (b : Bool) (z : Angle) :=
  ∫⁻ t, ∫⁻ v, A (consTrajectory (b,z,t) v) ∂infiniteLaw z.2 ∂finiteLaw z.1

theorem branchTest_eq {A : Trajectory → ℝ≥0∞} (hA : Measurable A) (b : Bool) (z : Angle) :
    branchTest A b z =
      ENNReal.ofReal (Fcrit z.1) * ENNReal.ofReal (H z.2) * angleTest A b z := by
  have hG : Measurable (fun t : FiniteTree => headTest A (b,z,t)) :=
    (measurable_headTest hA).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [branchTest, finiteLaw, lintegral_smul_measure, mul_assoc, angleTest,
    ← lintegral_const_mul _ hG]
  congr 1
  apply lintegral_congr
  intro t
  have hc : Measurable (consTrajectory (b,z,t)) :=
    measurable_consTrajectory.comp (measurable_const.prodMk measurable_id)
  rw [headTest, consKernel_apply, lintegral_map hA hc, infiniteLaw, lintegral_smul_measure]
  rfl

theorem measurable_branchTest {A : Trajectory → ℝ≥0∞} (hA : Measurable A) (b : Bool) :
    Measurable (branchTest A b) := by
  simp_rw [funext (branchTest_eq hA b)]
  exact ((measurable_Fcrit.comp measurable_fst).ennreal_ofReal.mul
    (measurable_H.comp measurable_snd).ennreal_ofReal).mul (measurable_angleTest hA b)

end WP.V5.Brownian.BC.P0AuthorRebase
