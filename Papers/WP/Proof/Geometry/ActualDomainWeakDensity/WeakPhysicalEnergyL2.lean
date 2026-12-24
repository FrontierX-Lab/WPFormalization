import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.ActualH1AngularTrace

/-! Finite original physical weak energy supplies BOTH ordinary cell L2
derivatives. Local weak integrability supplies their genuine measurability;
no derivative L2 or Fourier/trace hypothesis is inserted. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem weak_physical_energy_finite_derivative_memLp (ell lo hi : ℝ) (hell : 0 < ell)
    (u gx gy : Plane → ℂ) (hw : WeakGradientOn (openCylinder lo hi) u gx gy)
    (hE : (∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity ell gx gy p)
      ∂modeCellMeasure lo hi) < ⊤) :
    MemLp gx 2 (modeCellMeasure lo hi) ∧ MemLp gy 2 (modeCellMeasure lo hi) := by
  have hsub : Ioo lo hi ×ˢ Icc (0 : ℝ) 1 ⊆ openCylinder lo hi := fun _ hp => hp.1
  have hm : modeCellMeasure lo hi ≤ volume.restrict (openCylinder lo hi) :=
    Measure.restrict_mono hsub le_rfl
  have hx := hw.2.1.aestronglyMeasurable.mono_measure hm
  have hy := hw.2.2.1.aestronglyMeasurable.mono_measure hm
  have hweight : Continuous (fun p : Plane => ell * Real.cosh p.1) :=
    continuous_const.mul (Real.continuous_cosh.comp continuous_fst)
  have hinv : Continuous (fun p : Plane => (ell * Real.cosh p.1)⁻¹) :=
    hweight.inv₀ (fun p => (mul_pos hell (Real.cosh_pos p.1)).ne')
  have hd : AEStronglyMeasurable (cylinderWeakPhysicalDensity ell gx gy)
      (modeCellMeasure lo hi) :=
    (hweight.aestronglyMeasurable.mul (hx.norm.pow 2)).add
      (hinv.aestronglyMeasurable.mul (hy.norm.pow 2))
  have hD : Integrable (cylinderWeakPhysicalDensity ell gx gy) (modeCellMeasure lo hi) :=
    (lintegral_ofReal_ne_top_iff_integrable hd
      (Eventually.of_forall (cylinderWeakPhysicalDensity_nonneg ell hell gx gy))).mp hE.ne
  have hradial (p : Plane) : ‖gx p‖ ^ 2 ≤
      ell⁻¹ * cylinderWeakPhysicalDensity ell gx gy p := by
    have ha : ell ≤ ell * Real.cosh p.1 := by nlinarith [Real.one_le_cosh p.1]
    have hlow : ell * ‖gx p‖ ^ 2 ≤ cylinderWeakPhysicalDensity ell gx gy p := by
      exact (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans
        (le_add_of_nonneg_right (mul_nonneg
          (inv_nonneg.mpr (mul_nonneg hell.le (Real.cosh_pos p.1).le)) (sq_nonneg _)))
    calc
      ‖gx p‖ ^ 2 = ell⁻¹ * (ell * ‖gx p‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hell.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hell.le)
  have hangular (p : Plane) (hp : p ∈ Ioo lo hi ×ˢ Icc (0 : ℝ) 1) :
      ‖gy p‖ ^ 2 ≤ (ell * Real.cosh (|lo| + |hi|)) *
        cylinderWeakPhysicalDensity ell gx gy p := by
    have hpos : 0 < ell * Real.cosh p.1 := mul_pos hell (Real.cosh_pos p.1)
    have hl : (ell * Real.cosh p.1)⁻¹ * ‖gy p‖ ^ 2 ≤
        cylinderWeakPhysicalDensity ell gx gy p :=
      le_add_of_nonneg_left (mul_nonneg hpos.le (sq_nonneg _))
    have hr : |p.1| ≤ |lo| + |hi| := by
      apply abs_le.mpr
      constructor <;> linarith [hp.1.1, hp.1.2, le_abs_self lo, neg_abs_le lo,
        le_abs_self hi, neg_abs_le hi, abs_nonneg lo, abs_nonneg hi]
    have hc : ell * Real.cosh p.1 ≤ ell * Real.cosh (|lo| + |hi|) := by
      apply mul_le_mul_of_nonneg_left _ hell.le
      apply Real.cosh_le_cosh.mpr
      rwa [abs_of_nonneg (add_nonneg (abs_nonneg lo) (abs_nonneg hi))]
    calc
      ‖gy p‖ ^ 2 = (ell * Real.cosh p.1) *
          ((ell * Real.cosh p.1)⁻¹ * ‖gy p‖ ^ 2) := by
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      _ ≤ (ell * Real.cosh p.1) * cylinderWeakPhysicalDensity ell gx gy p :=
        mul_le_mul_of_nonneg_left hl hpos.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hc
        (cylinderWeakPhysicalDensity_nonneg ell hell gx gy p)
  constructor
  · apply (memLp_two_iff_integrable_sq_norm hx).mpr
    apply (hD.const_mul ell⁻¹).mono' (hx.norm.pow 2)
    exact Eventually.of_forall fun p => by
      simpa only [Pi.pow_apply, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖gx p‖)] using hradial p
  · apply (memLp_two_iff_integrable_sq_norm hy).mpr
    apply (hD.const_mul (ell * Real.cosh (|lo| + |hi|))).mono' (hy.norm.pow 2)
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
    simpa only [Pi.pow_apply, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ‖gy p‖)] using hangular p hp

end WP.V5.Stage1.FermiCollar
