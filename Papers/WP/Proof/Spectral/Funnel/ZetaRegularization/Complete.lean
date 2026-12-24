import Papers.WP.Proof.Spectral.Funnel.ZetaRegularization.ErrorBound
import Papers.WP.Proof.Spectral.Funnel.WaistLogarithmic.Integrability

/-! The original actual zeta decomposition and locally uniform error,
with the true meromorphic pole domain kept explicit. The error itself is
holomorphic THROUGH that pole and is the constructed logarithmic derivative. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ZetaRegularization
open WP WP.External WP.V5.Spectral ModelZeta PinchingProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open Set Complex

/-- Complete actual source formula plus the paper's uniform compact error
bound, no divisor/error hypothesis and no new ordinary result field. -/
theorem source_actual_zeta_regularization_complete_of_slices
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : WP.External.HyperbolicPacking.AmbientRealization H}
    {hc : WP.V5.Local.Joint.CompleteAmbient A}
    {Bsrc : WP.V5.Local.Joint.SourceBundle A hc}
    {Wsrc : ClassicalWPSource Bsrc} (D : ClassicalBorderedSlices Wsrc)
    (F : SchulzeExact.NormalSourceFamily) (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z) :
    (∀ s : Waist, AnalyticOnNhd ℂ (regularizedError (Z s) s.val) (rightHalfPlane (1 / 2)) ∧
      ∀ z ∈ rightHalfPlane (1 / 2), z ≠ (modelExponent s.val : ℂ) →
        logDeriv (Z s) z = (2 * z - 1) / spectralFactor s.val z +
          waistLogSeries s.val z + regularizedError (Z s) s.val z) ∧
    (∀ S : ℝ, 0 < S → ∀ K : Set ℂ, IsCompact K → K ⊆ rightHalfPlane (1 / 2) →
      ∃ M : ℝ, 0 < M ∧ ∀ s : Waist, s.val ≤ S → ∀ z ∈ K,
        ‖regularizedError (Z s) s.val z‖ ≤ M) := by
  refine ⟨?_, actual_regularized_error_uniform_compact_of_slices D F Z hZ⟩
  intro s
  obtain ⟨hzero, hsimple, hother⟩ := actual_zeta_zero_data_of_slices D F Z hZ s
  have hd := actual_model_exponent_gt_half s
  exact ⟨regularized_error_analytic (Z s) s.val s.property hd (hZ s).1 hzero hsimple hother,
    fun z hz hne => zeta_logDeriv_decomposition (Z s) s.val s.property hd (hZ s).1
      hzero hsimple hother z hz hne⟩

theorem source_actual_zeta_regularization_complete
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (F : SchulzeExact.NormalSourceFamily) (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z) :
    (∀ s : Waist, AnalyticOnNhd ℂ (regularizedError (Z s) s.val) (rightHalfPlane (1 / 2)) ∧
      ∀ z ∈ rightHalfPlane (1 / 2), z ≠ (modelExponent s.val : ℂ) →
        logDeriv (Z s) z = (2 * z - 1) / spectralFactor s.val z +
          waistLogSeries s.val z + regularizedError (Z s) s.val z) ∧
    (∀ S : ℝ, 0 < S → ∀ K : Set ℂ, IsCompact K → K ⊆ rightHalfPlane (1 / 2) →
      ∃ M : ℝ, 0 < M ∧ ∀ s : Waist, s.val ≤ S → ∀ z ∈ K,
        ‖regularizedError (Z s) s.val z‖ ≤ M) :=
  source_actual_zeta_regularization_complete_of_slices Dsrc.slices F Z hZ


/-- Both paragraphs of the existing source node, including the exact
D_s logarithmic series and its true weighted pinching integrability. -/
theorem source_actual_regularization_full
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (F : SchulzeExact.NormalSourceFamily) (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z) :
    ((∀ s : Waist, AnalyticOnNhd ℂ (regularizedError (Z s) s.val) (rightHalfPlane (1 / 2)) ∧
      ∀ z ∈ rightHalfPlane (1 / 2), z ≠ (modelExponent s.val : ℂ) →
        logDeriv (Z s) z = (2 * z - 1) / spectralFactor s.val z +
          waistLogSeries s.val z + regularizedError (Z s) s.val z) ∧
    (∀ S : ℝ, 0 < S → ∀ K : Set ℂ, IsCompact K → K ⊆ rightHalfPlane (1 / 2) →
      ∃ M : ℝ, 0 < M ∧ ∀ s : Waist, s.val ≤ S → ∀ z ∈ K,
        ‖regularizedError (Z s) s.val z‖ ≤ M)) ∧
    (∀ s : Waist, ∀ z ∈ rightHalfPlane (1 / 2),
      logDeriv (waistFactor s.val) z = waistLogSeries s.val z) ∧
    (∀ S : ℝ, 0 < S → ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ S →
      ∀ z : ℂ, 1 / 2 ≤ z.re → ‖logDeriv (waistFactor s) z‖ ≤ C * (1 + |Real.log s|)) ∧
    (∀ S : ℝ, 0 < S → ∀ z ∈ rightHalfPlane (1 / 2),
      MeasureTheory.IntegrableOn (fun s : ℝ =>
        ((Real.sinh (s / 2) / (4 * Real.pi ^ 2) : ℝ) : ℂ) * logDeriv (waistFactor s) z)
          (Ioc 0 S) MeasureTheory.volume) := by
  refine ⟨source_actual_zeta_regularization_complete G H A Bsrc Wsrc Dsrc F Z hZ, ?_, ?_, ?_⟩
  · intro s z hz
    exact waist_logDeriv_eq_source_series s.val s.property z (by
      change 0 < z.re; have h : 1 / 2 < z.re := hz; linarith)
  · intro S _hS
    exact WaistLog.waist_logDeriv_uniform_logarithmic (1 / 2) S (by norm_num)
  · intro S _hS z hz
    exact WaistLog.weighted_waist_logDeriv_integrable S z (by
      have h : 1 / 2 < z.re := hz; linarith)

end WP.V5.Spectral.ZetaRegularization
