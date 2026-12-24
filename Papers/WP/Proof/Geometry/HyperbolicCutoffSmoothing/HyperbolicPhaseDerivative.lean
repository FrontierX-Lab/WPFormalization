import Papers.WP.Proof.Geometry.HyperbolicCutoffSmoothing.HyperbolicKernel
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section

open Filter Set Metric
open scoped UpperHalfPlane ContDiff Topology

namespace WP.Geometry.HyperbolicModel.CutoffSmoothing

private theorem radialPhase_differential (z w : ℍ) (v : ℂ) :
    fderiv ℝ (fun p => radialPhase p (w : ℂ)) (z : ℂ) v =
      ((z.re - w.re) * v.re + (z.im - w.im) * v.im) / (z.im * w.im) -
        (((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) * v.im) / (2 * z.im ^ 2 * w.im) := by
  let F (t : ℝ) := radialPhase ((z : ℂ) + t • v) (w : ℂ)
  let A (t : ℝ) := z.re - w.re + t * v.re
  let B (t : ℝ) := z.im - w.im + t * v.im
  let C (t : ℝ) := 2 * (z.im + t * v.im) * w.im
  have hFormula : F = fun t => 1 + (A t ^ 2 + B t ^ 2) / C t := by
    funext t
    simp only [F, radialPhase, A, B, C, Complex.real_smul, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
    ring
  have hA : HasDerivAt A v.re 0 := by
    simpa only [A, id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const v.re).const_add (z.re - w.re)
  have hB : HasDerivAt B v.im 0 := by
    simpa only [B, id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const v.im).const_add (z.im - w.im)
  have hIm : HasDerivAt (fun t : ℝ => z.im + t * v.im) v.im 0 := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const v.im).const_add z.im
  have hC : HasDerivAt C (2 * v.im * w.im) 0 := (hIm.const_mul 2).mul_const w.im
  have hCne : C 0 ≠ 0 := by
    simpa [C] using mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) z.im_ne_zero) w.im_ne_zero
  have hDer := (((hA.pow 2).add (hB.pow 2)).div hC hCne).const_add 1
  change HasDerivAt (fun t => 1 + (A t ^ 2 + B t ^ 2) / C t) _ 0 at hDer
  rw [← hFormula] at hDer
  have hSmooth : ContDiffAt ℝ ∞ (fun p => radialPhase p (w : ℂ)) (z : ℂ) := by
    have hp : ((z : ℂ), (w : ℂ)) ∈ upper ×ˢ upper := ⟨z.im_pos, w.im_pos⟩
    have hOpen : IsOpen (upper ×ˢ upper) :=
      UpperHalfPlane.isOpen_upperHalfPlaneSet.prod UpperHalfPlane.isOpen_upperHalfPlaneSet
    exact ((radialPhase_smooth _ hp).contDiffAt (hOpen.mem_nhds hp)).comp (z : ℂ)
      (f := fun x : ℂ => (x, (w : ℂ)))
      (contDiffAt_id.prodMk contDiffAt_const)
  have hLine : HasDerivAt (fun t : ℝ => (z : ℂ) + t • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (z : ℂ)
  have hZero : (fun t : ℝ => (z : ℂ) + t • v) 0 = (z : ℂ) := by simp
  have hBase := (hSmooth.differentiableAt (by simp)).hasFDerivAt
  rw [← hZero] at hBase
  have hExact := hBase.comp_hasDerivAt 0 hLine
  have hExact' : HasDerivAt F (fderiv ℝ (fun p => radialPhase p (w : ℂ)) (z : ℂ) v) 0 := by
    simpa only [F, Function.comp_def, zero_smul, add_zero] using hExact
  rw [hExact'.unique hDer]
  simp only [A, B, C, zero_mul, add_zero, Nat.reduceSub, pow_one, Nat.cast_ofNat,
    Pi.add_apply, Pi.pow_apply]
  field_simp [z.im_ne_zero, w.im_ne_zero]
  <;> ring

/-- The norm of the differential in the physical metric is uniformly bounded
on the prescribed distance range. -/
theorem radialPhase_physical_derivative_bound (z w : ℍ) (hw : dist z w ≤ 3) :
    z.im * ‖fderiv ℝ (fun p => radialPhase p (w : ℂ)) (z : ℂ)‖ ≤ 5 * Real.cosh 3 := by
  let q := Real.cosh 3
  let N := (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2
  let d := ‖(z : ℂ) - w‖
  have hq : 1 ≤ q := Real.one_le_cosh _
  have hN : N = d ^ 2 := by
    rw [show d ^ 2 = Complex.normSq ((z : ℂ) - w) by dsimp [d]; rw [Complex.sq_norm]]
    simp only [N, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
    ring
  have hNBound : N ≤ 2 * z.im * w.im * (q - 1) := by
    have hCosh : Real.cosh (dist z w) ≤ q := by
      rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      exact hw
    rw [← radialPhase_eq_cosh, radialPhase] at hCosh
    change 1 + N / (2 * z.im * w.im) ≤ q at hCosh
    have h := (div_le_iff₀ (show 0 < 2 * z.im * w.im by positivity)).mp
      (show N / (2 * z.im * w.im) ≤ q - 1 by linarith)
    nlinarith
  have hIm : z.im ≤ 2 * q * w.im := by
    apply (mul_le_mul_iff_left₀ z.im_pos).mp
    dsimp only [N] at hNBound
    nlinarith [sq_nonneg (z.re - w.re), sq_nonneg w.im]
  have hdb : d ≤ 2 * q * w.im := by
    apply le_of_sq_le_sq _ (by positivity [w.im_pos, hq])
    rw [← hN]
    calc
      N ≤ 2 * z.im * w.im * (q - 1) := hNBound
      _ ≤ 2 * (2 * q * w.im) * w.im * (q - 1) := by
        gcongr
      _ ≤ (2 * q * w.im) ^ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ q by linarith) (sq_nonneg w.im)]
  have hFirst (v : ℂ) :
      |((z.re - w.re) * v.re + (z.im - w.im) * v.im) / w.im| ≤ 4 * q * ‖v‖ := by
    rw [abs_div, abs_of_pos w.im_pos, div_le_iff₀ w.im_pos]
    have hx : |z.re - w.re| ≤ d := Complex.abs_re_le_norm ((z : ℂ) - w)
    have hy : |z.im - w.im| ≤ d := Complex.abs_im_le_norm ((z : ℂ) - w)
    have h₁ := mul_le_mul hx (Complex.abs_re_le_norm v) (abs_nonneg _) (norm_nonneg _)
    have h₂ := mul_le_mul hy (Complex.abs_im_le_norm v) (abs_nonneg _) (norm_nonneg _)
    have h := abs_add_le ((z.re - w.re) * v.re) ((z.im - w.im) * v.im)
    rw [abs_mul, abs_mul] at h
    linarith [mul_le_mul_of_nonneg_right hdb (norm_nonneg v)]
  have hSecond (v : ℂ) :
      |N * v.im / (2 * z.im * w.im)| ≤ (q - 1) * ‖v‖ := by
    rw [abs_div, abs_mul, abs_of_nonneg (by dsimp [N]; positivity),
      abs_of_pos (show 0 < 2 * z.im * w.im by positivity),
      div_le_iff₀ (show 0 < 2 * z.im * w.im by positivity)]
    exact (mul_le_mul hNBound (Complex.abs_im_le_norm v) (abs_nonneg _)
      (show 0 ≤ 2 * z.im * w.im * (q - 1) by positivity)).trans_eq (by ring)
  let T := fderiv ℝ (fun p => radialPhase p (w : ℂ)) (z : ℂ)
  have hOp : ‖T‖ ≤ (5 * q) / z.im := by
    apply ContinuousLinearMap.opNorm_le_bound T (by positivity [z.im_pos, hq])
    intro v
    rw [Real.norm_eq_abs]
    have hScaled : |T v| * z.im ≤ (5 * q) * ‖v‖ := by
      rw [mul_comm _ z.im, ← abs_of_pos z.im_pos, ← abs_mul,
        show T v = _ from radialPhase_differential z w v]
      have hScale :
          z.im * ((((z.re - w.re) * v.re + (z.im - w.im) * v.im) / (z.im * w.im)) -
            (((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) * v.im) / (2 * z.im ^ 2 * w.im)) =
            ((z.re - w.re) * v.re + (z.im - w.im) * v.im) / w.im -
            N * v.im / (2 * z.im * w.im) := by
        dsimp only [N]
        field_simp [z.im_ne_zero, w.im_ne_zero]
        <;> ring
      rw [hScale]
      have h := abs_add_le (((z.re - w.re) * v.re + (z.im - w.im) * v.im) / w.im)
        (-(N * v.im / (2 * z.im * w.im)))
      rw [← sub_eq_add_neg, abs_neg] at h
      exact h.trans (by linarith [hFirst v, hSecond v, norm_nonneg v])
    calc
      _ ≤ (5 * q * ‖v‖) / z.im := (le_div_iff₀ z.im_pos).2 hScaled
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left hOp z.im_pos.le).trans_eq (by
    dsimp only [q]
    field_simp [z.im_ne_zero])

/-- Its differential vanishes outside the compact radial range. -/
theorem kernel_differential_zero_of_far (z w : ℍ) (h : 3 < dist z w) :
    fderiv ℝ (fun p => complexKernel p (w : ℂ)) (z : ℂ) = 0 := by
  have hCosh : Real.cosh 3 ≤ Real.cosh (dist z w) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      abs_of_nonneg dist_nonneg]
    exact h.le
  have hPhase : 2 < radialPhase (z : ℂ) w :=
    cosh_three_gt_two.trans_le (by simpa only [radialPhase_eq_cosh] using hCosh)
  have hC : ContinuousAt (fun p => radialPhase p (w : ℂ)) (z : ℂ) := by
    have hp : ((z : ℂ), (w : ℂ)) ∈ upper ×ˢ upper := ⟨z.im_pos, w.im_pos⟩
    have hU : IsOpen (upper ×ˢ upper) :=
      UpperHalfPlane.isOpen_upperHalfPlaneSet.prod UpperHalfPlane.isOpen_upperHalfPlaneSet
    have hMap : Continuous (fun x : ℂ => (x, (w : ℂ))) := continuous_id.prodMk continuous_const
    exact ((radialPhase_smooth _ hp).contDiffAt (hU.mem_nhds hp)).continuousAt.comp
      (f := fun x : ℂ => (x, (w : ℂ))) hMap.continuousAt
  have he : (fun p => complexKernel p (w : ℂ)) =ᶠ[𝓝 (z : ℂ)] (0 : ℂ → ℝ) := by
    filter_upwards [hC.tendsto.eventually (eventually_gt_nhds hPhase)] with p hp
    exact normalizedProfile_zero hp.le
  rw [he.fderiv_eq]
  exact fderiv_const_apply (0 : ℝ)

/-- The normalized radial kernel has a uniform physical derivative bound. -/
theorem exists_kernel_physical_derivative_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ z w : ℍ,
      z.im * ‖fderiv ℝ (fun p => complexKernel p (w : ℂ)) (z : ℂ)‖ ≤ B := by
  have hDiff : Continuous (deriv normalizedProfile) :=
    (normalizedProfile_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))).continuous_deriv_one
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := Real.cosh 3)).exists_bound_of_continuousOn
    hDiff.continuousOn
  let M := max 1 C
  let B := M * (5 * Real.cosh 3)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B, hB, fun z w => ?_⟩
  by_cases hw : dist z w ≤ 3
  · let P := fun p : ℂ => radialPhase p (w : ℂ)
    let DK := fderiv ℝ (fun p => complexKernel p (w : ℂ)) (z : ℂ)
    have hP : DifferentiableAt ℝ P (z : ℂ) := by
      have hp : ((z : ℂ), (w : ℂ)) ∈ upper ×ˢ upper := ⟨z.im_pos, w.im_pos⟩
      have hU : IsOpen (upper ×ˢ upper) :=
        UpperHalfPlane.isOpen_upperHalfPlaneSet.prod UpperHalfPlane.isOpen_upperHalfPlaneSet
      exact (((radialPhase_smooth _ hp).contDiffAt (hU.mem_nhds hp)).comp (z : ℂ)
        (f := fun x : ℂ => (x, (w : ℂ)))
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    have hK (v : ℂ) :
        DK v = deriv normalizedProfile (P z) * fderiv ℝ P (z : ℂ) v := by
      have h := ((normalizedProfile_smooth.differentiable (by simp) (P z)).hasDerivAt.hasFDerivAt.comp
        (z : ℂ) hP.hasFDerivAt).fderiv
      simpa only [DK, complexKernel, P, Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] using
        congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h
    have hMem : P z ∈ Icc 1 (Real.cosh 3) := by
      rw [show P z = Real.cosh (dist z w) from radialPhase_eq_cosh z w]
      refine ⟨Real.one_le_cosh _, (Real.cosh_le_cosh).2 ?_⟩
      simpa only [abs_of_nonneg dist_nonneg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] using hw
    have hNorm : ‖deriv normalizedProfile (P z)‖ ≤ M :=
      (hC _ hMem).trans (le_max_right _ _)
    have hPhase : ‖fderiv ℝ P (z : ℂ)‖ ≤ (5 * Real.cosh 3) / z.im := by
      apply (le_div_iff₀ z.im_pos).2
      simpa only [mul_comm] using radialPhase_physical_derivative_bound z w hw
    have hOp : ‖DK‖ ≤ B / z.im := by
      apply ContinuousLinearMap.opNorm_le_bound DK (by positivity)
      intro v
      rw [hK, norm_mul]
      have hApply := (fderiv ℝ P (z : ℂ)).le_opNorm v
      calc
        _ ≤ M * (((5 * Real.cosh 3) / z.im) * ‖v‖) :=
          mul_le_mul hNorm (hApply.trans (mul_le_mul_of_nonneg_right hPhase (norm_nonneg _)))
            (norm_nonneg _) hM.le
        _ = _ := by dsimp only [B]; ring
    exact (mul_le_mul_of_nonneg_left hOp z.im_pos.le).trans_eq (by field_simp [z.im_ne_zero])
  · simp only [kernel_differential_zero_of_far z w (lt_of_not_ge hw), norm_zero, mul_zero]
    exact hB.le

end WP.Geometry.HyperbolicModel.CutoffSmoothing
