import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualInfinityTailGauge
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-! The actual positive lambda ray, with honest matrix-vector and tail budgets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveRayActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter PainleveInfinityActual
open scoped Topology Matrix.Norms.Elementwise

abbrev Vec2 := Fin 2 → ℂ

def rayUnit : Vec2 := ![0, 1]
def rayL (k : ℤ) (x : ℂ) : ℝ := 6 * infinityEBound k x

def rayRadius (k : ℤ) (x : ℂ) : ℝ :=
  max (infinityTailRadius k x) (max (1 + |x.re|) ((8 * (rayL k x + 1)) ^ 2))

def rayKernel (x : ℂ) (r s : ℝ) : Mat2 :=
  !![Complex.exp (-2 * (infinityTheta x s - infinityTheta x r)), 0; 0, 1]

lemma rayL_nonneg (k : ℤ) (x : ℂ) : 0 ≤ rayL k x :=
  mul_nonneg (by norm_num) (infinityEBound_nonneg k x)

lemma rayRadius_pos (k : ℤ) (x : ℂ) : 0 < rayRadius k x := by
  have h : 0 < infinityTailRadius k x := by
    have hb := infinityFBound_nonneg k x
    dsimp [infinityTailRadius]
    positivity
  exact h.trans_le (le_max_left _ _)

lemma rayRadius_phase (k : ℤ) (x : ℂ) : 1 + |x.re| ≤ rayRadius k x :=
  (le_max_left _ _).trans (le_max_right _ _)

lemma rayRadius_tail (k : ℤ) (x : ℂ) : infinityTailRadius k x ≤ rayRadius k x :=
  le_max_left _ _

lemma rayRadius_contraction (k : ℤ) (x : ℂ) :
    4 * rayL k x / Real.sqrt (rayRadius k x) ≤ 1 / 2 := by
  have hL := rayL_nonneg k x
  have hR := rayRadius_pos k x
  have hR2 : (8 * (rayL k x + 1)) ^ 2 ≤ rayRadius k x :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hs := Real.sq_sqrt hR.le
  have hsn := Real.sqrt_nonneg (rayRadius k x)
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hR)).mpr
  nlinarith

lemma real_ray_slit {r : ℝ} (hr : 0 < r) : (r : ℂ) ∈ slitPlane := by
  exact Complex.ofReal_mem_slitPlane.mpr hr

lemma branchRoot_real {r : ℝ} (hr : 0 ≤ r) : branchRoot (r : ℂ) = (Real.sqrt r : ℂ) := by
  rw [branchRoot, Real.sqrt_eq_rpow]
  simpa using (Complex.ofReal_cpow hr (1 / 2)).symm

lemma rayTheta_hasDerivAt (x : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => (infinityTheta x s).re)
      (2 * Real.sqrt r ^ 3 + x.re / (2 * Real.sqrt r)) r := by
  have ht := (infinityTheta_hasDerivAt x (real_ray_slit hr)).real_of_complex
  convert ht using 1
  rw [branchRoot_real hr.le]
  simp [Complex.div_re, Complex.normSq, pow_succ]
  field_simp

lemma rayTheta_deriv_nonneg {x : ℂ} {r : ℝ} (hr : 1 + |x.re| ≤ r) :
    0 ≤ 2 * Real.sqrt r ^ 3 + x.re / (2 * Real.sqrt r) := by
  have hr0 : 0 < r := by have := abs_nonneg x.re; linarith
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have he := Real.sq_sqrt hr0.le
  apply (mul_nonneg_iff_of_pos_right (by positivity : 0 < 2 * Real.sqrt r)).mp
  have hx := neg_abs_le x.re
  have h1 : 1 ≤ r := by have := abs_nonneg x.re; linarith
  have hrr : r ≤ r ^ 2 := by nlinarith
  have hbase : 0 ≤ 4 * r ^ 2 + x.re := by linarith
  have hid : (2 * Real.sqrt r ^ 3 + x.re / (2 * Real.sqrt r)) *
      (2 * Real.sqrt r) = 4 * r ^ 2 + x.re := by
    field_simp
    have he4 : Real.sqrt r ^ 4 = r ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, he]
    nlinarith [he4]
  rw [hid]
  exact hbase

lemma rayTheta_monotone (x : ℂ) {R : ℝ} (hR : 1 + |x.re| ≤ R) :
    MonotoneOn (fun r : ℝ => (infinityTheta x r).re) (Ici R) := by
  have h0 : 0 < R := by have := abs_nonneg x.re; linarith
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici R)
  · intro r hr
    exact (rayTheta_hasDerivAt x (h0.trans_le hr)).continuousAt.continuousWithinAt
  · intro r hr
    exact (rayTheta_hasDerivAt x (h0.trans_le (interior_subset hr))).hasDerivWithinAt
  · intro r hr
    exact rayTheta_deriv_nonneg (hR.trans (interior_subset hr))

lemma rayKernel_scalar_bound {x : ℂ} {R r s : ℝ} (hR : 1 + |x.re| ≤ R)
    (hr : R ≤ r) (hrs : r ≤ s) :
    ‖Complex.exp (-2 * (infinityTheta x s - infinityTheta x r))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  apply Real.exp_le_one_iff.mpr
  have hm := rayTheta_monotone x hR hr (hr.trans hrs) hrs
  simp only [mul_re, sub_re, neg_re]
  norm_num
  linarith

lemma rayKernel_mulVec_bound {x : ℂ} {R r s : ℝ} (hR : 1 + |x.re| ≤ R)
    (hr : R ≤ r) (hrs : r ≤ s) (v : Vec2) : ‖rayKernel x r s *ᵥ v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
  intro i
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rayKernel]
    change ‖Complex.exp (-2 * (infinityTheta x s - infinityTheta x r)) * v 0 + 0 * v 1‖ ≤ _
    rw [zero_mul, add_zero, norm_mul]
    exact (mul_le_mul_of_nonneg_right (rayKernel_scalar_bound hR hr hrs) (norm_nonneg _)).trans
      (by simpa using norm_le_pi_norm v 0)
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rayKernel]
    change ‖0 * v 0 + 1 * v 1‖ ≤ _
    simpa using norm_le_pi_norm v 1

lemma mat2_mulVec_bound (A : Mat2) (v : Vec2) : ‖A *ᵥ v‖ ≤ 2 * ‖A‖ * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hA j : ‖A i j‖ ≤ ‖A‖ := (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  calc
    _ ≤ ‖A i 0 * v 0‖ + ‖A i 1 * v 1‖ := norm_add_le _ _
    _ = ‖A i 0‖ * ‖v 0‖ + ‖A i 1‖ * ‖v 1‖ := by rw [norm_mul, norm_mul]
    _ ≤ ‖A‖ * ‖v‖ + ‖A‖ * ‖v‖ := by
      gcongr <;> first | exact hA _ | exact norm_le_pi_norm v _
    _ = _ := by ring

lemma rayResidual_bound {k : ℤ} {x : ℂ} {r : ℝ} (hr : rayRadius k x ≤ r) :
    ‖infinityR5 k x (r : ℂ)‖ ≤ rayL k x * r ^ (-3 / 2 : ℝ) := by
  have hr0 := (rayRadius_pos k x).trans_le hr
  have htail : infinityTailRadius k x ≤ ‖(r : ℂ)‖ := by
    rw [Complex.norm_of_nonneg hr0.le]
    exact (rayRadius_tail k x).trans hr
  have hb := infinityR5_uniform_tail_bound (k := k) (x := x)
    (Complex.ofReal_ne_zero.mpr hr0.ne') htail
  simpa only [rayL, Complex.norm_of_nonneg hr0.le] using hb

lemma ray_power_integrable {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => s ^ (-3 / 2 : ℝ)) (Ioi r) :=
  integrableOn_Ioi_rpow_of_lt (by norm_num) hr

lemma ray_power_integral {r : ℝ} (hr : 0 < r) :
    ∫ s : ℝ in Ioi r, s ^ (-3 / 2 : ℝ) = 2 / Real.sqrt r := by
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) hr]
  norm_num
  rw [Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
  ring

lemma ray_F5_det_ne_zero {k : ℤ} {x : ℂ} {r : ℝ} (hr : rayRadius k x ≤ r) :
    Matrix.det (infinityF5 k x (r : ℂ)) ≠ 0 := by
  have hr0 := (rayRadius_pos k x).trans_le hr
  have hb : infinityTailRadius k x ≤ ‖(r : ℂ)‖ := by
    rw [Complex.norm_of_nonneg hr0.le]
    exact (rayRadius_tail k x).trans hr
  have hd := congrArg Matrix.det (infinityF5_inverse_tail hb).2.1
  rw [Matrix.det_mul, Matrix.det_one] at hd
  intro hzero
  rw [hzero, zero_mul] at hd
  exact zero_ne_one hd

lemma actualResidual_differentiableAt {k : ℤ} {x lam : ℂ} (hslit : lam ∈ slitPlane)
    (hdet : Matrix.det (infinityF5 k x lam) ≠ 0) :
    DifferentiableAt ℂ (infinityR5 k x) lam := by
  have hF := infinityF5_hasDerivAt k x hslit
  have hInv := (mat2_det_hasDerivAt hF).inv hdet |>.smul (mat2_adjugate_hasDerivAt hF)
  have hSum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (branchRoot_inv_pow_hasDerivAt hslit (i.val + 3)).smul_const (infinityECoefficient k x i))
  have heq : infinityE5 k x =ᶠ[𝓝 lam] fun z => ∑ i : Fin 5,
      (branchRoot z ^ (i.val + 3))⁻¹ • infinityECoefficient k x i := by
    filter_upwards [eventually_ne_nhds (slitPlane_ne_zero hslit)] with z hz
    exact infinityE5_exact_laurent k x hz
  have hE := hSum.congr_of_eventuallyEq heq
  exact (mat2_hasDerivAt_mul hInv hE).differentiableAt

lemma rayResidual_continuousOn (k : ℤ) (x : ℂ) :
    ContinuousOn (fun r : ℝ => infinityR5 k x (r : ℂ)) (Ici (rayRadius k x)) := by
  intro r hr
  have hr0 := (rayRadius_pos k x).trans_le hr
  have hc := (actualResidual_differentiableAt (real_ray_slit hr0)
    (ray_F5_det_ne_zero hr)).continuousAt
  exact (hc.comp continuous_ofReal.continuousAt).continuousWithinAt

lemma rayKernel_continuousOn (k : ℤ) (x : ℂ) (r : ℝ) :
    ContinuousOn (fun s : ℝ => rayKernel x r s) (Ici (rayRadius k x)) := by
  have hTheta : ContinuousOn (fun s : ℝ => infinityTheta x s) (Ici (rayRadius k x)) := by
    intro s hs
    have hs0 := (rayRadius_pos k x).trans_le hs
    exact (infinityTheta_hasDerivAt x (real_ray_slit hs0)).comp_ofReal.continuousAt
      |>.continuousWithinAt
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · change ContinuousOn (fun s : ℝ => Complex.exp
      (-2 * (infinityTheta x s - infinityTheta x r))) _
    exact Complex.continuous_exp.comp_continuousOn ((hTheta.sub continuousOn_const).const_mul _)
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const

end WP.Analysis.PainleveRayActual
