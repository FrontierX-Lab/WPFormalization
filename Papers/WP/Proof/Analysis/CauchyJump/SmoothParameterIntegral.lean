module

public import Papers.WP.Proof.Analysis.CauchyJump.SmoothTestFamily
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace WP.V5.Task2.CriticalMoving.CauchyJump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem hasDerivAt_slice₂ (f : ℝ × ℝ → E) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (p x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ f (p, y)) (fderiv ℝ f (p, x) (0, 1)) x :=
  (hf.differentiable (by simp) (p, x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x p).prodMk (hasDerivAt_id x))

private theorem hasDerivAt_integral_smooth_slice (f : ℝ × ℝ → E)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {K : Set ℝ} (hK : IsCompact K) (x : ℝ) :
    HasDerivAt (fun y ↦ ∫ t in K, f (t, y))
      (∫ t in K, fderiv ℝ f (t, x) (0, 1)) x := by
  let D : ℝ × ℝ → E := fun p ↦ fderiv ℝ f p (0, 1)
  have hD : ContDiff ℝ (⊤ : ℕ∞) D :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hConnected : IsCompact (K ×ˢ Metric.closedBall x 1) :=
    hK.prod (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := hConnected.exists_bound_of_continuousOn hD.continuous.continuousOn
  have hMeas (y : ℝ) : AEStronglyMeasurable (fun t ↦ f (t, y)) (volume.restrict K) :=
    (hf.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hInt : IntegrableOn (fun t ↦ f (t, x)) K volume :=
    (hf.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact hK
  have hDerivMeas : AEStronglyMeasurable (fun t ↦ D (t, x)) (volume.restrict K) :=
    (hD.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hBound : ∀ᵐ t ∂volume.restrict K, ∀ y ∈ Metric.ball x 1, ‖D (t, y)‖ ≤ B := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with t ht
    exact fun y hy ↦ hB (t, y) ⟨ht, Metric.ball_subset_closedBall hy⟩
  have hBInt : IntegrableOn (fun _ : ℝ ↦ B) K volume :=
    integrableOn_const hK.measure_lt_top.ne
  have hDeriv : ∀ᵐ t ∂volume.restrict K, ∀ y ∈ Metric.ball x 1,
      HasDerivAt (fun u ↦ f (t, u)) (D (t, y)) y :=
    ae_of_all _ fun t y _ ↦ hasDerivAt_slice₂ f hf t y
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x one_pos) (Eventually.of_forall hMeas) hInt hDerivMeas hBound hBInt hDeriv).2

/-- All derivatives of a jointly smooth real-parameter family may be taken
under integration over a fixed compact interval or compact test support. -/
theorem iteratedDeriv_integral_smooth_slice (f : ℝ × ℝ → E)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {K : Set ℝ} (hK : IsCompact K) (n : ℕ) :
    iteratedDeriv n (fun x ↦ ∫ t in K, f (t, x)) =
      fun x ↦ ∫ t in K, iteratedDeriv n (fun y ↦ f (t, y)) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    let Dn : ℝ × ℝ → E := fun p ↦ iteratedDeriv n (fun y ↦ f (p.1, y)) p.2
    have hDn : ContDiff ℝ (⊤ : ℕ∞) Dn := contDiff_iteratedDeriv_slice f hf n
    rw [(hasDerivAt_integral_smooth_slice Dn hDn hK x).deriv]
    apply integral_congr_ae
    exact ae_of_all _ fun t ↦ by
      simp only [iteratedDeriv_succ]
      exact (hasDerivAt_slice₂ Dn hDn t x).deriv.symm

theorem contDiff_integral_smooth_slice (f : ℝ × ℝ → E)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {K : Set ℝ} (hK : IsCompact K) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∫ t in K, f (t, x)) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [iteratedDeriv_integral_smooth_slice f hf hK n]
  intro x
  exact (hasDerivAt_integral_smooth_slice _ (contDiff_iteratedDeriv_slice f hf n) hK x).differentiableAt

end WP.V5.Task2.CriticalMoving.CauchyJump
