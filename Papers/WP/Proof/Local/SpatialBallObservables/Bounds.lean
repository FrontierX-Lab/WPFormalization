import Papers.WP.Proof.Local.SpatialBallObservables.Kernel
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
universe v w
open Set MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane NNReal ENNReal
namespace WP.V5.Local.SpatialBall
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.Local.AreaRootedBalls WP.V5.MeasuredGeometry WP.External WP.External.HyperbolicPacking
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A}

theorem measurable_spatialAverage (B : SourceBundle A hcomplete)
    (C : QuotientClassicalGeometry) (g n : ℕ) (hs : WP.Stable g n) (r : ℝ≥0)
    (F : CompactGHP → ℝ) (hF : Measurable F) :
    Measurable (fun X => spatialAverage B C g n hs X r F) := by
  simp_rw [spatialAverage_eq_ball_integral B C g n hs _ r F hF]
  exact (hF.stronglyMeasurable.integral_kernel (κ := sourceBallKernel B C g n hs r)).measurable

theorem abs_spatialAverage_le (B : SourceBundle A hcomplete)
    (C : QuotientClassicalGeometry) (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (r : ℝ≥0) (F : CompactGHP → ℝ)
    (hF : Measurable F) (M : ℝ) (hbound : ∀ b, |F b| ≤ M) :
    |spatialAverage B C g n hs X r F| ≤ M := by
  rw [spatialAverage_eq_ball_integral B C g n hs X r F hF]
  have : IsProbabilityMeasure (sourceBallLaw B C g n hs X r) := by
    change IsProbabilityMeasure (sourceBallKernel B C g n hs r X)
    infer_instance
  simpa [Real.norm_eq_abs, measureReal_def] using
    (norm_integral_le_of_norm_le_const (f := F) (C := M) (μ := sourceBallLaw B C g n hs X r)
      (ae_of_all _ fun b => by simpa only [Real.norm_eq_abs] using hbound b))

theorem centered_spatialAverage_memLp (B : SourceBundle A hcomplete)
    (C : QuotientClassicalGeometry) (g n : ℕ) (hs : WP.Stable g n) (r : ℝ≥0)
    (hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0)
    (F : CompactGHP → ℝ) (hF : Measurable F)
    (M : ℝ) (hbound : ∀ b, |F b| ≤ M) (c : ℝ) (p : ℝ≥0∞) :
    MemLp (fun X => spatialAverage B C g n hs X r F - c) p (wpProbability G g n) := by
  let := wpProbability_isProbabilityMeasure G g n hs hpos
  apply MemLp.of_bound ((measurable_spatialAverage B C g n hs r F hF).sub_const c).aestronglyMeasurable
    (M + |c|)
  exact ae_of_all _ fun X => (norm_sub_le _ _).trans (by
    simpa only [Real.norm_eq_abs] using
      add_le_add (abs_spatialAverage_le B C g n hs X r F hF M hbound) (le_refl |c|))

/-- The MemLp conjunct of the original quenched target holds without any
limit or concentration input. The center may be ANY real number. -/
theorem quenched_memLp_clause (B : SourceBundle A hcomplete)
    (C : QuotientClassicalGeometry) (g n : ℕ → ℕ)
    (hs : ∀ k, WP.Stable (g k) (n k))
    (hpos : ∀ k, G.wpMeasure (g k) (n k) (fun _ => 0) univ ≠ 0)
    (r : ℝ≥0) (F : CompactGHP → ℝ) (hF : Measurable F)
    (hbound : ∃ M : ℝ, ∀ b, |F b| ≤ M) (c : ℝ) :
    ∀ k, MemLp (fun X => spatialAverage B C (g k) (n k) (hs k) X r F - c)
      2 (wpProbability G (g k) (n k)) := by
  obtain ⟨M,hM⟩ := hbound
  intro k
  exact centered_spatialAverage_memLp B C (g k) (n k) (hs k) r (hpos k) F hF M hM c 2

end WP.V5.Local.SpatialBall
