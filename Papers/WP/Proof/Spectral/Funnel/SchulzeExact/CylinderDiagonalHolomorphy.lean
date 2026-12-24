import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CylinderFreeKernelDiagonalTail
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! The nonidentity diagonal beyond a fixed physical radius is a genuinely
holomorphic correction, for the actual cylinder and its parabolic limit. -/

noncomputable section
set_option autoImplicit false

open Filter Set MeasureTheory
open scoped NNReal

namespace WP.V5.Spectral.SchulzeExact

private abbrev Rep := {n : ℤ // n ≠ 0}

private theorem cylinder_diagonal_displacement_power
    (ell : ℝ≥0) (a A r : ℝ) (hA : 0 < A) (ha : A < a) (hr : 0 < r) (n : Rep) :
    let σ := pinchingCylinderDiagonalDisplacement ell a n.val
    A^2 ≤ σ ∧ σ^(-r) ≤ a^(-(2*r)) * |(n.val : ℝ)|^(-(2*r)) := by
  dsimp only
  have ha₀ := hA.trans ha
  have hn : (1 : ℝ) ≤ |(n.val : ℝ)| := by exact_mod_cast Int.one_le_abs n.property
  have hAn : A ≤ a * |(n.val : ℝ)| := ha.le.trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hn ha₀.le)
  have hP : 0 < a * |(n.val : ℝ)| := hA.trans_le hAn
  have hd : (a*|(n.val : ℝ)|)^2 ≤ pinchingCylinderDiagonalDisplacement ell a n.val := by
    rw [mul_pow,sq_abs,← mul_pow]
    exact pinchingCylinderDiagonalDisplacement_lower ell a n.val ell.property
  refine ⟨((sq_le_sq₀ hA.le hP.le).mpr hAn).trans hd,?_⟩
  calc
    _ ≤ ((a*|(n.val : ℝ)|)^2)^(-r) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hP) hd (neg_nonpos.mpr hr.le)
    _ = (a*|(n.val : ℝ)|)^(-(2*r)) := by
      rw [← Real.rpow_natCast_mul hP.le]
      congr 1
      push_cast
      ring
    _ = _ := Real.mul_rpow ha₀.le (abs_nonneg _)

set_option maxHeartbeats 850000 in
-- The continuous radial restriction and dominated integral are both elaborated here.
/-- The actual subtracted elementary diagonal on the far side of a
common physical cutoff continues to the entire spectral right half-plane. -/
theorem free_hyperbolic_cylinder_diagonal_weighted_tail
    (ell : ℝ≥0) (A : ℝ) (hA : 0 < A) (W : ℝ → ℝ)
    (hW : Measurable W) (hWBound : ∀ a, ‖W a‖ ≤ 1)
    (z : ℂ) (hz : 1 / 2 < z.re) :
    let G (q : ℂ) (a : ℝ) := (W a : ℂ) * ∑' n : Rep,
      freeHyperbolicResolventKernel q (pinchingCylinderDiagonalDisplacement ell a n.val)
    IntegrableOn (G z) (Ioi A) ∧ AnalyticAt ℂ (fun q => ∫ a in Ioi A, G q a) z := by
  intro G
  let r := ((1/2 : ℝ) + z.re)/2
  let R := z.re+1
  let V : Set ℂ := {w | r < w.re ∧ w.re < R}
  let μ : Measure ℝ := volume.restrict (Ioi A)
  have hz₀ : (1/2 : ℝ) < z.re := hz
  have hr : 1/2 < r := by dsimp only [r]; linarith
  have hr₀ : 0 < r := by linarith
  have hV : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hzV : z ∈ V := ⟨by dsimp only [r]; linarith,by dsimp only [R]; linarith⟩
  obtain ⟨C,hC,hKernel⟩ :=
    free_hyperbolic_resolvent_kernel_power_bound r R (A^2) hr₀ (sq_pos_of_pos hA)
  let w (n : Rep) := |(n.val : ℝ)|^(-(2*r))
  let D (n : Rep) (q : ℂ) (a : ℝ) :=
    freeHyperbolicResolventKernel q (pinchingCylinderDiagonalDisplacement ell a n.val)
  let F (q : ℂ) (a : ℝ) := ∑' n, D n q a
  have hSum : Summable w := (Real.summable_abs_int_rpow (show 1 < 2*r by linarith)).comp_injective
    Subtype.val_injective
  have hNorm (n : Rep) (q : ℂ) (hq : q ∈ V) (a : ℝ) (ha : A < a) :
      ‖D n q a‖ ≤ (C*a^(-(2*r)))*w n := by
    obtain ⟨hSmall,hPow⟩ := cylinder_diagonal_displacement_power ell a A r hA ha hr₀ n
    exact (hKernel q _ hq.1.le hq.2.le hSmall).trans
      ((mul_le_mul_of_nonneg_left hPow hC).trans_eq (mul_assoc _ _ _).symm)
  have hAbs (q : ℂ) (hq : q ∈ V) (a : ℝ) (ha : A < a) :
      Summable (fun n => ‖D n q a‖) :=
    (hSum.mul_left (C*a^(-(2*r)))).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => hNorm n q hq a ha)
  have hDom : ∀ᵐ a ∂μ, ∀ q ∈ V, ‖F q a‖ ≤ (C*a^(-(2*r)))*(∑' n, w n) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with a ha q hq
    calc
      _ ≤ ∑' n, ‖D n q a‖ := norm_tsum_le_tsum_norm (hAbs q hq a ha)
      _ ≤ ∑' n, (C*a^(-(2*r)))*w n := (hAbs q hq a ha).tsum_le_tsum
        (fun n => hNorm n q hq a ha) (hSum.mul_left _)
      _ = _ := tsum_mul_left
  have hHol : ∀ᵐ a ∂μ, DifferentiableOn ℂ (fun q => F q a) V := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with a ha
    have hD (n : Rep) : DifferentiableOn ℂ (fun q => D n q a) V := by
      obtain ⟨hSmall,_⟩ := cylinder_diagonal_displacement_power ell a A r hA ha hr₀ n
      have hAN := free_hyperbolic_resolvent_kernel_analyticOnNhd _
        ((sq_pos_of_pos hA).trans_le hSmall)
      exact hAN.differentiableOn.mono (fun q hq => hr₀.trans hq.1)
    exact Complex.differentiableOn_tsum_of_summable_norm (hSum.mul_left (C*a^(-(2*r)))) hD hV
      (fun n q hq => hNorm n q hq a ha)
  have hMeas (q : ℂ) (hq : q ∈ V) : AEStronglyMeasurable (F q) μ := by
    have hCont (n : Rep) : ContinuousOn (fun a => D n q a) (Ioi A) := by
      let g (a : ℝ) : ℂ × ℝ := (q,pinchingCylinderDiagonalDisplacement ell a n.val)
      have hg : Continuous g := continuous_const.prodMk
        ((continuous_pinchingCylinderDiagonalDisplacement n.val).comp
          (continuous_const.prodMk continuous_id))
      have hMaps : MapsTo g (Ioi A) {p | 0 < p.1.re ∧ 0 < p.2} := fun a ha =>
        ⟨hr₀.trans hq.1,(sq_pos_of_pos hA).trans_le
          (cylinder_diagonal_displacement_power ell a A r hA ha hr₀ n).1⟩
      have hk : ContinuousOn (fun p : ℂ × ℝ => freeHyperbolicResolventKernel p.1 p.2)
          {p | 0 < p.1.re ∧ 0 < p.2} := free_hyperbolic_resolvent_kernel_continuousOn
      have hc := hk.comp hg.continuousOn hMaps
      exact hc
    have hMono (a : ℝ) (ha : A < a) : a^(-(2*r)) ≤ A^(-(2*r)) :=
      Real.rpow_le_rpow_of_nonpos hA ha.le (by linarith)
    have hF : ContinuousOn (F q) (Ioi A) := continuousOn_tsum hCont
      (hSum.mul_left (C*A^(-(2*r)))) fun n a ha => (hNorm n q hq a ha).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMono a ha) hC)
          (Real.rpow_nonneg (abs_nonneg _) _))
    exact hF.aestronglyMeasurable measurableSet_Ioi
  have hI : Integrable (fun a => (C*a^(-(2*r)))*(∑' n, w n)) μ :=
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -(2*r) < -1) hA).const_mul C).mul_const _
  have hGMeas (q : ℂ) (hq : q ∈ V) : AEStronglyMeasurable (G q) μ :=
    (Complex.continuous_ofReal.measurable.comp hW).aestronglyMeasurable.mul (hMeas q hq)
  have hGBound : ∀ᵐ a ∂μ, ∀ q ∈ V, ‖G q a‖ ≤ (C*a^(-(2*r)))*(∑' n, w n) := by
    filter_upwards [hDom] with a ha q hq
    change ‖((W a : ℝ) : ℂ) * F q a‖ ≤ _
    rw [norm_mul,Complex.norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hWBound a)).trans (ha q hq)
  have hGInt : IntegrableOn (G z) (Ioi A) :=
    hI.mono' (hGMeas z hzV) (hGBound.mono fun a ha => ha z hzV)
  let G₀ (q : ℂ) (a : ℝ) := if q ∈ V then G q a else 0
  have hGg (q : ℂ) (hq : q ∈ V) (a : ℝ) : G₀ q a = G q a := ite_eq_left hq
  have hMeas₀ (q : ℂ) : AEStronglyMeasurable (G₀ q) μ := by
    by_cases hq : q ∈ V
    · simpa only [G₀,hq,ite_true] using hGMeas q hq
    · simpa only [G₀,hq,ite_false] using aestronglyMeasurable_const (b := (0 : ℂ)) (μ := μ)
  have hHol₀ : ∀ᵐ a ∂μ, DifferentiableOn ℂ (fun q => G₀ q a) V := by
    filter_upwards [hHol] with a ha
    have hG : DifferentiableOn ℂ (fun q => G q a) V := ha.const_mul _
    exact hG.congr (fun q hq => hGg q hq a)
  have hDom₀ : ∀ᵐ a ∂μ, ∀ q ∈ V, ‖G₀ q a‖ ≤ (C*a^(-(2*r)))*(∑' n, w n) := by
    filter_upwards [hGBound] with a ha q hq
    rw [hGg q hq]
    exact ha q hq
  have h := WP.Analysis.differentiableOn_integral_of_holomorphic_dominated hV hMeas₀ hHol₀ hDom₀ hI
  have h' : DifferentiableOn ℂ (fun q => ∫ a, G q a ∂μ) V := h.congr fun q hq =>
    integral_congr_ae (ae_of_all _ (fun a => (hGg q hq a).symm))
  exact ⟨hGInt,h'.analyticOnNhd hV z hzV⟩

/-- After a physical bounded soft cutoff, the complete nonidentity
cylinder or unit cusp tail is holomorphic in the original spectral half-plane. -/
theorem free_hyperbolic_cylinder_diagonal_weighted_tail_analyticOnNhd
    (ell : ℝ≥0) (A : ℝ) (hA : 0 < A) (W : ℝ → ℝ)
    (hW : Measurable W) (hWBound : ∀ a, ‖W a‖ ≤ 1) :
    AnalyticOnNhd ℂ (fun z => ∫ a in Ioi A, (W a : ℂ) * ∑' n : Rep,
      freeHyperbolicResolventKernel z (pinchingCylinderDiagonalDisplacement ell a n.val))
      {z | 1/2 < z.re} :=
  fun z hz => (free_hyperbolic_cylinder_diagonal_weighted_tail ell A hA W hW hWBound z hz).2

end WP.V5.Spectral.SchulzeExact
