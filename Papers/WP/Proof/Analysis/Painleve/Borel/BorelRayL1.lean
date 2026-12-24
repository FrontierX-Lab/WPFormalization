import Papers.WP.Proof.Analysis.Painleve.Borel.BorelRayGrowth
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Filter MeasureTheory
open WP.External.PainleveAnalytic

lemma slitBorelH_unitRay_weighted_L1 {u : ℂ} (hunit : ‖u‖=1) (him : u.im≠0) :
    ∃ b U : ℝ, 0<b ∧ 0<U ∧
      IntegrableOn (fun t : ℝ => Real.exp (-b*t)*‖slitBorelH ((t:ℂ)*u)‖) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, Real.exp (-b*t)*‖slitBorelH ((t:ℂ)*u)‖)≤U := by
  let B := 2/|u.im|
  let b := rayVolterraWeight B
  let ρ := rayVolterraRadius B
  have hB : 0<B := div_pos (by norm_num) (abs_pos.mpr him)
  have hb : 0<b := (rayVolterra_parameters B hB).1
  have hρ : 0<ρ := (rayVolterra_parameters B hB).2.1
  have hbound (t : ℝ) (ht : 0≤t) :
      Real.exp (-(b+1)*t)*‖slitBorelH ((t:ℂ)*u)‖ ≤ ρ*Real.exp (-t) := by
    calc
      _ ≤ Real.exp (-(b+1)*t)*(ρ*Real.exp (b*t)) :=
        mul_le_mul_of_nonneg_left (slitBorelH_unitRay_exp_bound hunit him t ht) (Real.exp_nonneg _)
      _ = ρ*(Real.exp (-(b+1)*t)*Real.exp (b*t)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have hc : Continuous (fun t : ℝ => Real.exp (-(b+1)*t)*‖slitBorelH ((t:ℂ)*u)‖) := by
    have hh := slitBorelH_unitRay_continuous him
    fun_prop
  have hm : IntegrableOn (fun t : ℝ => ρ*Real.exp (-t)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul ρ
  have hle : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      Real.exp (-(b+1)*t)*‖slitBorelH ((t:ℂ)*u)‖ ≤ ρ*Real.exp (-t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hbound t ht.le
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-(b+1)*t)*‖slitBorelH ((t:ℂ)*u)‖) (Ioi 0) := by
    apply hm.mono' hc.aestronglyMeasurable
    filter_upwards [hle] with t ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0≤Real.exp (-(b+1)*t)*‖slitBorelH ((t:ℂ)*u)‖)] using ht
  refine ⟨b+1,ρ,by linarith,hρ,hi,?_⟩
  calc
    _ ≤ ∫ t : ℝ in Ioi 0, ρ*Real.exp (-t) := integral_mono_ae hi hm hle
    _ = ρ := by rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

/-- The exact original fixed-ray L1 field, proved for the actual single slit
continuation. The constants may depend on the chosen non-Stokes angle. -/
theorem slitBorelH_fixed_ray_L1 :
    ∀ φ : ℝ, 0 < |φ| → |φ| < Real.pi/2 →
      ∃ b U : ℝ, 0<b ∧ 0<U ∧
        IntegrableOn (fun t : ℝ => Real.exp (-b*t)*‖slitBorelH (ray φ t)‖) (Ioi 0) ∧
        (∫ t : ℝ in Ioi 0, Real.exp (-b*t)*‖slitBorelH (ray φ t)‖)≤U := by
  intro φ hφ hφpi
  let u : ℂ := Complex.exp (Complex.I*(φ:ℂ))
  have hunit : ‖u‖=1 := by
    simp [u, Complex.norm_exp, Complex.mul_re]
  have him : u.im≠0 := by
    have hlt : |φ| < Real.pi := hφpi.trans (by linarith [Real.pi_pos])
    have hn : Real.sin φ≠0 := by
      rw [ne_eq, Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.mp hlt).1 (abs_lt.mp hlt).2]
      exact (abs_pos.mp hφ)
    simpa [u, Complex.exp_im, Complex.mul_re, Complex.mul_im] using hn
  simpa only [ray, u] using slitBorelH_unitRay_weighted_L1 hunit him

end WP.Analysis.PainleveBorel
