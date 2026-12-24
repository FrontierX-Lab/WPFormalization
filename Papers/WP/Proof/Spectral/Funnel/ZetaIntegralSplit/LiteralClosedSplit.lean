import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NormalFamily
import Papers.WP.Proof.Spectral.Funnel.ZetaIntegralSplit.Complete

/-! Equation (15.15) on the closed differential operator of the literal
funnel. The source continuation and the nonnegative-waist family are supplied
on their original groups. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.ZetaSplit

open MeasureTheory Set
open WP WP.External WP.V5.Spectral ModelZeta IntegratedAnalytic
open WP.V5.Task2.CriticalMoving.Next
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.FunnelLongWaist WP.V5.Spectral.FunnelEnergyProof

universe u v w

variable (hSchulze : SchulzeExact.JointNormalizedContinuityTarget)

/-- The actual positive-waist restriction of the registered Schulze
continuation, whose normalization is the oriented primitive Euler product. -/
def literalSchulzeZeta (s : Waist) (z : ℂ) : ℂ :=
  (Classical.choose hSchulze) ⟨s.val, s.property.le⟩ z

theorem literal_schulze_zeta_continuation : ActualZetaContinuation (literalSchulzeZeta hSchulze) := by
  intro s
  have h := (Classical.choose_spec hSchulze).1
    ⟨s.val, s.property.le⟩
  refine ⟨h.1.differentiableOn, ?_⟩
  intro z hz
  exact h.2 z hz

/-- The paper numerator with the actual bottom of the specified closed
funnel Laplacian in its denominator. -/
def literalModelIntegrand (z : ℂ) (s : ℝ) : ℂ :=
  if hs : 0 < s then
    (FunnelLaplace.waistWeight s : ℂ) *
      ((2 * z - 1) / ((actualFunnelEnergy literalFunnelFamily ⟨s, hs⟩ : ℂ) - z * (1 - z)))
  else 0

theorem literal_model_integrand_eq (z : ℂ) (s : ℝ) (hs : 0 < s) :
    literalModelIntegrand z s = modelIntegrand z s := by
  simp only [literalModelIntegrand, dite_eq_left hs, actual_funnel_spectral_bottom,
    modelIntegrand, spectralFactor]

/-- Exact original spectral-pole and holomorphic-tail decomposition for the
registered normalized continuation, using the same actual group's spectrum. -/
theorem literal_closed_funnel_zeta_integral_split
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : WP.External.HyperbolicPacking.AmbientRealization H}
    {hc : WP.V5.Local.Joint.CompleteAmbient A}
    {Bsrc : WP.V5.Local.Joint.SourceBundle A hc}
    {Wsrc : ClassicalWPSource Bsrc} (D : ClassicalBorderedSlices Wsrc)
    (sigma0 : ℝ) (hsigma : 1 / 2 < sigma0) :
    ∃ a S : ℝ, 1 / 2 < a ∧ a < sigma0 ∧ a < 1 ∧ 0 < S ∧
      AnalyticOnNhd ℂ (splitRemainder (literalSchulzeZeta hSchulze) S) (rightHalfPlane a) ∧
      ∀ z : ℂ, 1 < z.re →
        IntegrableOn (zetaIntegrand (literalSchulzeZeta hSchulze) z) (Ioi 0) ∧
        IntegrableOn (literalModelIntegrand z) (Ioc 0 S) ∧
        actualA (literalSchulzeZeta hSchulze) z =
          (∫ s in Ioc 0 S, literalModelIntegrand z s) + splitRemainder (literalSchulzeZeta hSchulze) S z := by
  obtain ⟨a, S, ha, hasigma, ha1, hS, hH, hA⟩ := source_actual_zeta_integral_split_of_slices
    D SchulzeExact.literalNormalSourceFamily (literalSchulzeZeta hSchulze)
    (literal_schulze_zeta_continuation hSchulze) sigma0 hsigma
  refine ⟨a, S, ha, hasigma, ha1, hS, hH, ?_⟩
  intro z hz
  obtain ⟨hint, heq⟩ := hA z hz
  have hpoint : EqOn (modelIntegrand z) (literalModelIntegrand z) (Ioc (0 : ℝ) S) :=
    fun s hs => (literal_model_integrand_eq z s hs.1).symm
  refine ⟨actual_A_absolutely_integrable (literalSchulzeZeta hSchulze)
    (literal_schulze_zeta_continuation hSchulze) z hz, hint.congr_fun hpoint measurableSet_Ioc, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioc hpoint]
  exact heq

/-- The actual regularized Selberg factor with the genuine simple
spectral pole removed. Both positive uniform compact bounds extend all
the way to the original pinching endpoint. -/
theorem literal_closed_funnel_regularized_zeta
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : WP.External.HyperbolicPacking.AmbientRealization H}
    {hc : WP.V5.Local.Joint.CompleteAmbient A}
    {Bsrc : WP.V5.Local.Joint.SourceBundle A hc}
    {Wsrc : ClassicalWPSource Bsrc} (D : ClassicalBorderedSlices Wsrc) :
    (∀ s : Waist,
      AnalyticOnNhd ℂ (regularizedZeta (literalSchulzeZeta hSchulze s) s.val) (rightHalfPlane (1 / 2)) ∧
      ∀ z ∈ rightHalfPlane (1 / 2),
        regularizedZeta (literalSchulzeZeta hSchulze s) s.val z ≠ 0 ∧
        (z ≠ (modelExponent s.val : ℂ) →
          regularizedZeta (literalSchulzeZeta hSchulze s) s.val z =
            literalSchulzeZeta hSchulze s z / (waistFactor s.val z *
              ((actualFunnelEnergy literalFunnelFamily s : ℂ) - z * (1 - z))))) ∧
    ActualPinchingRegularizationTarget (literalSchulzeZeta hSchulze) := by
  have hAnalytic := PinchingProof.source_regularized_zeta_analytic_zero_free_of_slices D
    SchulzeExact.literalNormalSourceFamily (literalSchulzeZeta hSchulze) (literal_schulze_zeta_continuation hSchulze)
  refine ⟨?_, PinchingProof.source_regularized_zeta_pinching_of_slices D
    SchulzeExact.literalNormalSourceFamily (literalSchulzeZeta hSchulze) (literal_schulze_zeta_continuation hSchulze)⟩
  intro s
  refine ⟨(hAnalytic s).1, fun z hz => ⟨(hAnalytic s).2 z hz, ?_⟩⟩
  intro hne
  have hzero := (ZetaRegularization.actual_zeta_zero_data_of_slices D
    SchulzeExact.literalNormalSourceFamily (literalSchulzeZeta hSchulze) (literal_schulze_zeta_continuation hSchulze) s).1
  rw [actual_funnel_spectral_bottom]
  exact regularized_zeta_eq_quotient (literalSchulzeZeta hSchulze s) s.val hzero z hne

/-- The exact source logarithmic derivative with the literal closed
spectral bottom and the original two-oriented-waist factor. The constructed
error is holomorphic through the cancelled pole and locally uniformly
bounded for the entire pinching family. -/
theorem literal_closed_funnel_logDerivative
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : WP.External.HyperbolicPacking.AmbientRealization H}
    {hc : WP.V5.Local.Joint.CompleteAmbient A}
    {Bsrc : WP.V5.Local.Joint.SourceBundle A hc}
    {Wsrc : ClassicalWPSource Bsrc} (D : ClassicalBorderedSlices Wsrc) :
    (∀ s : Waist,
      AnalyticOnNhd ℂ (regularizedError (literalSchulzeZeta hSchulze s) s.val) (rightHalfPlane (1 / 2)) ∧
      ∀ z ∈ rightHalfPlane (1 / 2), z ≠ (modelExponent s.val : ℂ) →
        logDeriv (literalSchulzeZeta hSchulze s) z =
          (2 * z - 1) / ((actualFunnelEnergy literalFunnelFamily s : ℂ) - z * (1 - z)) +
            logDeriv (waistFactor s.val) z + regularizedError (literalSchulzeZeta hSchulze s) s.val z) ∧
    (∀ S : ℝ, 0 < S → ∀ K : Set ℂ, IsCompact K → K ⊆ rightHalfPlane (1 / 2) →
      ∃ M : ℝ, 0 < M ∧ ∀ s : Waist, s.val ≤ S → ∀ z ∈ K,
        ‖regularizedError (literalSchulzeZeta hSchulze s) s.val z‖ ≤ M) ∧
    (∀ s : Waist, ∀ z ∈ rightHalfPlane (1 / 2),
      logDeriv (waistFactor s.val) z = waistLogSeries s.val z) ∧
    (∀ S : ℝ, 0 < S → ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ S →
      ∀ z : ℂ, 1 / 2 ≤ z.re → ‖logDeriv (waistFactor s) z‖ ≤ C * (1 + |Real.log s|)) ∧
    (∀ S : ℝ, 0 < S → ∀ z ∈ rightHalfPlane (1 / 2),
      IntegrableOn (fun s : ℝ => (FunnelLaplace.waistWeight s : ℂ) * logDeriv (waistFactor s) z)
        (Ioc 0 S)) := by
  obtain ⟨hLocal, hUniform⟩ :=
    ZetaRegularization.source_actual_zeta_regularization_complete_of_slices D
      SchulzeExact.literalNormalSourceFamily (literalSchulzeZeta hSchulze) (literal_schulze_zeta_continuation hSchulze)
  have hseries (s : Waist) (z : ℂ) (hz : z ∈ rightHalfPlane (1 / 2)) :
      logDeriv (waistFactor s.val) z = waistLogSeries s.val z :=
    waist_logDeriv_eq_source_series s.val s.property z (by
      change 0 < z.re
      have h : 1 / 2 < z.re := hz
      linarith)
  refine ⟨?_, hUniform, hseries, ?_, ?_⟩
  · intro s
    refine ⟨(hLocal s).1, ?_⟩
    intro z hz hne
    rw [actual_funnel_spectral_bottom, hseries s z hz]
    exact (hLocal s).2 z hz hne
  · intro S _hS
    exact WaistLog.waist_logDeriv_uniform_logarithmic (1 / 2) S (by norm_num)
  · intro S _hS z hz
    exact WaistLog.weighted_waist_logDeriv_integrable S z (by
      have h : 1 / 2 < z.re := hz
      linarith)

end WP.V5.Spectral.ZetaSplit
