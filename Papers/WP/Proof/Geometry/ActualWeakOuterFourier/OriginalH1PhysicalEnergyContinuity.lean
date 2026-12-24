import Papers.WP.Proof.Geometry.ActualWeakOuterFourier.OriginalL2Multiplier
import Papers.WP.Proof.Geometry.ActualNeumannH1Extension.OriginalH1Gluing

/-! The SAME smooth H1 approximation converges in the actual physical
energy on the outer unit strip. Both original Fermi weights are retained;
no desired extension bound or pointwise regularity of the limit is assumed. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem physical_radial_sqrt_memLp_top (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R) :
    MemLp (fun p : Plane => Real.sqrt (ell * Real.cosh p.1)) ∞
      (modeCellMeasure R (R + 1)) := by
  apply memLp_top_of_bound
    ((Real.continuous_sqrt.comp
      (continuous_const.mul (Real.continuous_cosh.comp continuous_fst))).aestronglyMeasurable)
    (Real.sqrt (ell * Real.cosh (R + 1)))
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
  change ‖Real.sqrt (ell * Real.cosh p.1)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ hell.le
  apply Real.cosh_le_cosh.mpr
  rw [abs_of_nonneg (hR.trans hp.1.1.le), abs_of_nonneg (by linarith : 0 ≤ R + 1)]
  exact hp.1.2.le

theorem physical_angular_sqrt_memLp_top (ell lo hi : ℝ) (hell : 0 < ell) :
    MemLp (fun p : Plane => Real.sqrt (ell * Real.cosh p.1)⁻¹) ∞
      (modeCellMeasure lo hi) := by
  have hc : Continuous (fun p : Plane => (ell * Real.cosh p.1)⁻¹) :=
    (continuous_const.mul (Real.continuous_cosh.comp continuous_fst)).inv₀
      (fun p => (mul_pos hell (Real.cosh_pos p.1)).ne')
  apply memLp_top_of_bound (Real.continuous_sqrt.comp hc).aestronglyMeasurable
    (Real.sqrt ell⁻¹)
  apply Eventually.of_forall
  intro p
  change ‖Real.sqrt (ell * Real.cosh p.1)⁻¹‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (inv_anti₀ hell (by nlinarith [Real.one_le_cosh p.1]))

theorem original_outer_H1_physical_energy_tendsto (ell R : ℝ)
    (hell : 0 < ell) (hR : 0 ≤ R) (seq : ℕ → Plane → ℂ)
    (hsmooth : smoothCylinderSequence seq) (f gx gy : Plane → ℂ)
    (hx : MemLp gx 2 (modeCellMeasure R (R + 1)))
    (hy : MemLp gy 2 (modeCellMeasure R (R + 1)))
    (hconv : cylinderH1Converges R (R + 1) seq f gx gy) :
    Tendsto (fun n => physicalCylinderEnergy ell R (R + 1) (seq n)) atTop
      (𝓝 (∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂modeCellMeasure R (R + 1))) := by
  let mu := modeCellMeasure R (R + 1)
  let phiR := fun p : Plane => Real.sqrt (ell * Real.cosh p.1)
  let phiT := fun p : Plane => Real.sqrt (ell * Real.cosh p.1)⁻¹
  have hpR : MemLp phiR ∞ mu := physical_radial_sqrt_memLp_top ell R hell hR
  have hpT : MemLp phiT ∞ mu := physical_angular_sqrt_memLp_top ell R (R + 1) hell
  have hrSq (p : Plane) : phiR p ^ 2 = ell * Real.cosh p.1 :=
    Real.sq_sqrt (mul_nonneg hell.le (Real.cosh_pos p.1).le)
  have htSq (p : Plane) : phiT p ^ 2 = (ell * Real.cosh p.1)⁻¹ :=
    Real.sq_sqrt (inv_nonneg.mpr (mul_nonneg hell.le (Real.cosh_pos p.1).le))
  have hsx (n : ℕ) : MemLp (cylinderDX (seq n)) 2 mu :=
    continuous_memLp_modeCell R (R + 1) _
      (((hsmooth n).1.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hsy (n : ℕ) : MemLp (cylinderDY (seq n)) 2 mu :=
    continuous_memLp_modeCell R (R + 1) _
      (((hsmooth n).1.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hdx : Tendsto (fun n => eLpNorm (cylinderDX (seq n) - gx) 2 mu) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconv
    · exact Eventually.of_forall (fun _ => bot_le)
    · exact Eventually.of_forall fun _ =>
        le_trans (le_add_left le_rfl) (le_add_right le_rfl)
  have hdy : Tendsto (fun n => eLpNorm (cylinderDY (seq n) - gy) 2 mu) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconv
    · exact Eventually.of_forall (fun _ => bot_le)
    · exact Eventually.of_forall (fun _ => le_add_left le_rfl)
  have hlimR := bounded_multiplier_L2_square_integral_tendsto mu phiR hpR
    (fun n => cylinderDX (seq n)) gx hsx hx hdx
  have hlimT := bounded_multiplier_L2_square_integral_tendsto mu phiT hpT
    (fun n => cylinderDY (seq n)) gy hsy hy hdy
  simp only [hrSq] at hlimR
  simp only [htSq] at hlimT
  have hiR (g : Plane → ℂ) (hg : MemLp g 2 mu) :
      Integrable (fun p => ell * Real.cosh p.1 * ‖g p‖ ^ 2) mu := by
    simpa only [hrSq] using bounded_multiplier_L2_square_integrable mu phiR hpR g hg
  have hiT (g : Plane → ℂ) (hg : MemLp g 2 mu) :
      Integrable (fun p => (ell * Real.cosh p.1)⁻¹ * ‖g p‖ ^ 2) mu := by
    simpa only [htSq] using bounded_multiplier_L2_square_integrable mu phiT hpT g hg
  have hfn (n : ℕ) : physicalCylinderEnergy ell R (R + 1) (seq n) =
      (∫ p, ell * Real.cosh p.1 * ‖cylinderDX (seq n) p‖ ^ 2 ∂mu) +
        ∫ p, (ell * Real.cosh p.1)⁻¹ * ‖cylinderDY (seq n) p‖ ^ 2 ∂mu := by
    rw [← cylinder_C1_physical_energy ell R (R + 1) hell.ne' (by linarith)
      (seq n) (hsmooth n).1]
    exact integral_add (hiR _ (hsx n)) (hiT _ (hsy n))
  have hff : (∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂mu) =
      (∫ p, ell * Real.cosh p.1 * ‖gx p‖ ^ 2 ∂mu) +
        ∫ p, (ell * Real.cosh p.1)⁻¹ * ‖gy p‖ ^ 2 ∂mu :=
    integral_add (hiR _ hx) (hiT _ hy)
  change Tendsto (fun n => physicalCylinderEnergy ell R (R + 1) (seq n)) atTop
    (𝓝 (∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂mu))
  simp only [hfn, hff]
  exact hlimR.add hlimT

end WP.V5.Stage1.FermiCollar
