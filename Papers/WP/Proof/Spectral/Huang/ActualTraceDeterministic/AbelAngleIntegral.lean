import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The elementary angular integral in the actual Abel L¹ estimate. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.ActualTraceDeterministic
open Set MeasureTheory

set_option maxHeartbeats 2000000 in
-- The singular substitution requires both the Jacobian and the endpoint estimates.
/-- Abel normalization on the genuinely singular open interval.
The sine change of variables proves integrability as well as the exact integral. -/
theorem abel_weighted_angle_integral (u : ℝ) (hu : 0 < u) (w : ℝ → ℝ)
    (hw : IntegrableOn (fun t => w (2 * Real.arsinh (Real.sinh (u / 2) * Real.sin t)))
      (Ioo 0 (Real.pi / 2))) :
    let k (r : ℝ) := Real.cosh (r/2) / √(Real.cosh u-Real.cosh r)
    IntegrableOn (fun r => k r*w r) (Ioo 0 u) ∧
      (∫ r in Ioo 0 u, k r*w r) =
        √2 * ∫ t in Ioo 0 (Real.pi / 2),
          w (2 * Real.arsinh (Real.sinh (u / 2) * Real.sin t)) := by
  intro k
  let S := Real.sinh (u/2)
  let R (t : ℝ) := 2 * Real.arsinh (S * Real.sin t)
  let D (t : ℝ) := 2 * (S * Real.cos t) / √(1+(S*Real.sin t)^2)
  let p := Real.pi / 2
  have hS : 0 < S := Real.sinh_pos_iff.mpr (half_pos hu)
  have hp : 0 < p := half_pos Real.pi_pos
  have hc : Continuous R :=
    continuous_const.mul (Real.continuous_arsinh.comp (continuous_const.mul Real.continuous_sin))
  have hD (t : ℝ) : HasDerivAt R (D t) t := by
    have hValue : D t = 2 * ((√(1+(S*Real.sin t)^2))⁻¹ * (S*Real.cos t)) := by
      dsimp only [D]
      ring
    rw [hValue]
    exact ((Real.hasDerivAt_arsinh (S * Real.sin t)).comp t
      ((Real.hasDerivAt_sin t).const_mul S)).const_mul 2
  have hMono : StrictMonoOn R (Icc 0 p) := by
    intro x hx y hy hxy
    have hsubset (z : ℝ) (hz : z ∈ Icc 0 p) : z ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨(neg_nonpos.mpr hp.le).trans hz.1, hz.2⟩
    exact mul_lt_mul_of_pos_left
      (Real.arsinh_strictMono (mul_lt_mul_of_pos_left
        (Real.strictMonoOn_sin (hsubset x hx) (hsubset y hy) hxy) hS)) (by norm_num)
  have hR0 : R 0 = 0 := by simp [R]
  have hRp : R p = u := by
    simp [R,p,S]
    ring
  have hImage : R '' Ioo 0 p = Ioo 0 u := by
    rw [hc.continuousOn.image_Ioo_of_strictMonoOn hp.le hMono,hR0,hRp]
  have hInj : InjOn R (Ioo 0 p) := hMono.injOn.mono Ioo_subset_Icc_self
  have hDeriv (t : ℝ) (_ : t ∈ Ioo 0 p) : HasDerivWithinAt R (D t) (Ioo 0 p) t :=
    (hD t).hasDerivWithinAt
  have hPt (t : ℝ) (ht : t ∈ Ioo 0 p) : |D t| • k (R t) = √2 := by
    have hcos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨(neg_nonpos.mpr hp.le).trans_lt ht.1, ht.2⟩
    have hsqrt : 0 < √(1+(S*Real.sin t)^2) := Real.sqrt_pos.2 (by positivity)
    have hDpos : 0 < D t := by unfold D; positivity
    have hC (a : ℝ) : Real.cosh (2*a) = 1+2*Real.sinh a ^ 2 := by
      rw [Real.cosh_two_mul]
      linarith only [Real.cosh_sq_sub_sinh_sq a]
    have hU : Real.cosh u = 1+2*S^2 := by
      rw [show u = 2*(u/2) by ring, hC]
    have hR : Real.cosh (R t) = 1+2*(S*Real.sin t)^2 := by
      unfold R
      rw [hC, Real.sinh_arsinh]
    have hDiff : Real.cosh u - Real.cosh (R t) = 2 * (S*Real.cos t)^2 := by
      rw [hU,hR]
      nlinarith only [congrArg (fun x : ℝ => 2*S^2*x) (Real.cos_sq_add_sin_sq t)]
    have hN : Real.cosh (R t/2) = √(1+(S*Real.sin t)^2) := by
      unfold R
      rw [show (2 * Real.arsinh (S * Real.sin t) / 2) =
        Real.arsinh (S * Real.sin t) by ring, Real.cosh_arsinh]
    have hDenom : √(Real.cosh u - Real.cosh (R t)) = √2 * (S*Real.cos t) := by
      rw [hDiff, Real.sqrt_mul (by norm_num), Real.sqrt_sq (mul_pos hS hcos).le]
    rw [abs_of_pos hDpos, smul_eq_mul]
    change D t * (Real.cosh (R t/2) / √(Real.cosh u-Real.cosh (R t))) = _
    rw [hN,hDenom]
    have hs2 : (√(2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
    unfold D
    field_simp [(mul_pos hS hcos).ne',hS.ne',hcos.ne',hsqrt.ne',
      (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne']
    nlinarith only [hs2]
  let f (r : ℝ) := k r*w r
  have hI := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hDeriv hInj f
  have hEq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hDeriv hInj f
  rw [hImage] at hI hEq
  have hP (t : ℝ) (ht : t∈Ioo 0 p) : |D t| • f (R t)=√2*w (R t) := by
    have h := hPt t ht
    rw [smul_eq_mul] at h
    rw [smul_eq_mul,show f (R t)=k (R t)*w (R t) from rfl,←mul_assoc,h]
  have hw' : IntegrableOn (fun t => √2*w (R t)) (Ioo 0 p) := hw.const_mul _
  refine ⟨hI.mpr (hw'.congr_fun (fun t ht => (hP t ht).symm) measurableSet_Ioo),?_⟩
  rw [hEq,setIntegral_congr_fun measurableSet_Ioo hP,integral_const_mul]

/-- Unit weight in the original physical Abel angle integral. -/
theorem abel_angle_integral (u : ℝ) (hu : 0 < u) :
    let k (r : ℝ) := Real.cosh (r/2) / √(Real.cosh u - Real.cosh r)
    IntegrableOn k (Ioo 0 u) ∧ (∫ r in Ioo 0 u, k r) = Real.pi / √2 := by
  have hP : 0<Real.pi / 2 := half_pos Real.pi_pos
  have hFin : (volume : Measure ℝ) (Ioo (0:ℝ) (Real.pi / 2))≠⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  obtain ⟨hI,hE⟩ := abel_weighted_angle_integral u hu (fun _ => 1) (integrableOn_const hFin)
  simp only [mul_one,setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_Ioo,sub_zero,
    ENNReal.toReal_ofReal hP.le] at hI hE
  refine ⟨hI,hE.trans ?_⟩
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hsn : (√(2:ℝ))≠0 := (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne'
  apply (eq_div_iff hsn).2
  nlinarith only [congrArg (fun x : ℝ => Real.pi*x) hs]

end WP.V5.Spectral.ActualTraceDeterministic
