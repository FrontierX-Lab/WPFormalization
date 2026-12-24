import Papers.WP.Proof.Spectral.Funnel.PinchingProof.PositiveRegularization
import Papers.WP.Proof.Spectral.Funnel.SchulzeFactors.Removable

/-! True OWN paper application: first the full actual spectral polynomial
is identified with beta-z(1-z) by the existing spectrum proof, then the
constructed dslope extension is used at its genuine zero. No hSch,
uniform beta bound, spectral list or eta input remains in this signature. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.PinchingProof
open WP WP.External WP.V5.Spectral
open WP.V5.Spectral.ModelZeta WP.V5.Task2.CriticalMoving.Next Set
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open scoped NNReal

theorem source_regularized_zeta_pinching_of_slices
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : WP.External.HyperbolicPacking.AmbientRealization H}
    {hc : WP.V5.Local.Joint.CompleteAmbient A}
    {Bsrc : WP.V5.Local.Joint.SourceBundle A hc}
    {Wsrc : ClassicalWPSource Bsrc} (D : ClassicalBorderedSlices Wsrc)
    (F : SchulzeExact.NormalSourceFamily)
    (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z) :
    ActualPinchingRegularizationTarget Z :=
  SchulzeFactors.source_pinching_of_actual_small_spectrum_of_slices D
    (SchulzeExact.positiveFamily F) (actual_positive_full_small_regularization F) Z hZ

theorem source_regularized_zeta_pinching
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (F : SchulzeExact.NormalSourceFamily)
    (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z) :
    ActualPinchingRegularizationTarget Z :=
  source_regularized_zeta_pinching_of_slices Dsrc.slices F Z hZ


/-- The FIRST paper clause, separately from the uniform bound: the
CONSTRUCTED removable quotient is genuinely holomorphic and zero-free. -/
theorem source_regularized_zeta_analytic_zero_free_of_slices
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : WP.External.HyperbolicPacking.AmbientRealization H}
    {hc : WP.V5.Local.Joint.CompleteAmbient A}
    {Bsrc : WP.V5.Local.Joint.SourceBundle A hc}
    {Wsrc : ClassicalWPSource Bsrc} (D : ClassicalBorderedSlices Wsrc)
    (F : SchulzeExact.NormalSourceFamily)
    (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z) :
    ∀ s : Waist,
      AnalyticOnNhd ℂ (regularizedZeta (Z s) s.val) (rightHalfPlane (1 / 2)) ∧
        ∀ z ∈ rightHalfPlane (1 / 2), regularizedZeta (Z s) s.val z ≠ 0 := by
  obtain ⟨_hfinite, R, hR, _hb⟩ := actual_positive_full_small_regularization F Z hZ
  intro s
  have heq : ∀ z ∈ rightHalfPlane (1 / 2), regularizedZeta (Z s) s.val z = R s z := by
    apply SchulzeFactors.regularized_eq_holomorphic_factor s (Z s) (R s)
      (actual_model_exponent_gt_half s) (hR s).1
    intro z hz
    have hf := ((hR s).2 z hz).2
    rw [SchulzeFactors.source_three_phantom_factor s.val s.property z,
      SchulzeFactors.actual_small_spectral_polynomial_of_slices D
        (SchulzeExact.positiveFamily F) s z] at hf
    exact hf
  refine ⟨?_, ?_⟩
  · exact (analyticOnNhd_congr (rightHalfPlane_isOpen (1 / 2)) (fun z hz => heq z hz)).2 (hR s).1
  · intro z hz
    rw [heq z hz]
    exact ((hR s).2 z hz).1

theorem source_regularized_zeta_analytic_zero_free
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (F : SchulzeExact.NormalSourceFamily)
    (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z) :
    ∀ s : Waist,
      AnalyticOnNhd ℂ (regularizedZeta (Z s) s.val) (rightHalfPlane (1 / 2)) ∧
        ∀ z ∈ rightHalfPlane (1 / 2), regularizedZeta (Z s) s.val z ≠ 0 :=
  source_regularized_zeta_analytic_zero_free_of_slices Dsrc.slices F Z hZ


/-- COMPLETE source lemma: both fixed-surface holomorphic/zero-free and
ALL compactK/parameterS bounds, including the constructed value at delta. -/
theorem source_regularized_zeta_pinching_full
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (F : SchulzeExact.NormalSourceFamily)
    (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z) :
    (∀ s : Waist,
      AnalyticOnNhd ℂ (regularizedZeta (Z s) s.val) (rightHalfPlane (1 / 2)) ∧
        ∀ z ∈ rightHalfPlane (1 / 2), regularizedZeta (Z s) s.val z ≠ 0) ∧
      ActualPinchingRegularizationTarget Z :=
  ⟨source_regularized_zeta_analytic_zero_free G H A Bsrc Wsrc Dsrc F Z hZ,
    source_regularized_zeta_pinching G H A Bsrc Wsrc Dsrc F Z hZ⟩

/-- The original normalized actual continuation is also supplied internally
by the precise family prior. The public target does not select a proof-carrying
regularized function or presume the paper's uniform conclusion. -/
theorem exists_source_regularized_zeta_pinching
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (F : SchulzeExact.NormalSourceFamily) :
    ∃ Z : Waist → ℂ → ℂ, ActualZetaContinuation Z ∧ ActualPinchingRegularizationTarget Z := by
  obtain ⟨Zall, hAll, _hjoint⟩ := SchulzePrior.joint_normalized_continuity
  let Z : Waist → ℂ → ℂ := fun s z => Zall ⟨s.val, s.property.le⟩ z
  have hZ : ActualZetaContinuation Z := by
    intro s
    refine ⟨(hAll ⟨s.val, s.property.le⟩).1.differentiableOn, ?_⟩
    intro z hz
    exact (hAll ⟨s.val, s.property.le⟩).2 z hz
  exact ⟨Z, hZ, source_regularized_zeta_pinching G H A Bsrc Wsrc Dsrc F Z hZ⟩

theorem exists_source_regularized_zeta_pinching_full
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (F : SchulzeExact.NormalSourceFamily) :
    ∃ Z : Waist → ℂ → ℂ, ActualZetaContinuation Z ∧
      (∀ s : Waist,
        AnalyticOnNhd ℂ (regularizedZeta (Z s) s.val) (rightHalfPlane (1 / 2)) ∧
          ∀ z ∈ rightHalfPlane (1 / 2), regularizedZeta (Z s) s.val z ≠ 0) ∧
        ActualPinchingRegularizationTarget Z := by
  obtain ⟨Z, hZ, _hb⟩ := exists_source_regularized_zeta_pinching G H A Bsrc Wsrc Dsrc F
  exact ⟨Z, hZ, source_regularized_zeta_pinching_full G H A Bsrc Wsrc Dsrc F Z hZ⟩

end WP.V5.Spectral.PinchingProof
