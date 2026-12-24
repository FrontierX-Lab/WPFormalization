import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiRay

/-! The directional divergence formula for a circular annulus. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

theorem strip (a b : ℝ) (ha : 0 ≤ a) (f : ℂ → ℂ) :
    (∫ z in {z | ‖z‖ ∈ Ioo a b}, f z) =
      ∫ p in Ioo a b ×ˢ Ioo (-π) π, p.1 • f (ray p.1 p.2) := by
  let S := Ioo a b ×ˢ Ioo (-π) π
  have hs : S ⊆ polarCoord.target :=
    Set.prod_mono (fun _ h => ha.trans_lt h.1) Subset.rfl
  change _ = ∫ p in S, p.1 • f (ray p.1 p.2)
  rw [← integral_indicator (show MeasurableSet {z : ℂ | ‖z‖ ∈ Ioo a b} from
    measurableSet_Ioo.preimage measurable_norm),
    ← Complex.integral_comp_polarCoord_symm, ← inter_eq_right.mpr hs,
    ← setIntegral_indicator (show MeasurableSet S from measurableSet_Ioo.prod measurableSet_Ioo)]
  refine setIntegral_congr_fun polarCoord.open_target.measurableSet ?_
  intro p hp
  have ht : 0 < p.1 := hp.1
  have hi : Complex.polarCoord.symm p ∈ {z | ‖z‖ ∈ Ioo a b} ↔ p ∈ S := by
    simp only [S, mem_ofPred, Complex.norm_polarCoord_symm, abs_of_pos ht, mem_prod]
    exact ⟨fun h₁ => ⟨h₁, hp.2⟩, fun h₁ => h₁.1⟩
  simp only [indicator, hi]
  rw [show Complex.polarCoord.symm p = ray p.1 p.2 from ray_polar _ _]
  split <;> simp

theorem continuous_unit : Continuous unit := by unfold unit; fun_prop
theorem continuous_rad (v : ℂ) : Continuous (rad v) :=
  continuous_re.comp (continuous_const.mul (continuous_unit.comp continuous_neg))
theorem continuous_ray : Continuous (fun p : ℝ × ℝ => ray p.1 p.2) :=
  continuous_fst.smul (continuous_unit.comp continuous_snd)

theorem angular_integral {f : ℂ → ℂ} (v : ℂ) (r : ℝ)
    (h : ∀ θ, ContDiffAt ℝ 1 f (ray r θ)) :
    (∫ θ in Ioo (-π) π, r • fderiv ℝ f (ray r θ) v) =
      ∫ θ in Ioo (-π) π, part f v r θ := by
  have hc : Continuous (ray r) := (continuous_const (y := r)).smul continuous_unit
  have hf : Continuous (fun θ => f (ray r θ)) :=
    continuous_iff_continuousAt.mpr fun θ => (h θ).continuousAt.comp hc.continuousAt
  have hd : Continuous (fun θ => fderiv ℝ f (ray r θ)) :=
    continuous_iff_continuousAt.mpr fun θ =>
      ((h θ).continuousAt_fderiv one_ne_zero).comp hc.continuousAt
  have hp : Continuous (part f v r) := (continuous_rad v).smul
    (hf.add ((continuous_const (y := r)).smul (hd.clm_apply continuous_unit)))
  have hq : Continuous (fun θ => r • fderiv ℝ f (ray r θ) v) :=
    (continuous_const (y := r)).smul (hd.clm_apply continuous_const)
  rw [← sub_eq_zero, ← integral_sub
    (hq.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (hp.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
      (by linarith [Real.pi_pos] : -π ≤ π)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => angular v r θ ((h θ).differentiableAt one_ne_zero))
    ((hq.sub hp).intervalIntegrable _ _)]
  simp [ray, tan, unit, Complex.exp_neg_pi_mul_I, Complex.exp_pi_mul_I]

end WP.Analysis.PlanarRegularity.Beltrami
