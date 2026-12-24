import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiGreen

/-! Compatibility of square-integrable derivatives across a radially matched circle. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

private theorem mul_integrable {f g : ℂ → ℂ} (hf : LocallyIntegrable f volume)
    (hg : Continuous g) (hc : HasCompactSupport g) : Integrable (fun x => f x * g x) := by
  have h := (integrable_indicator_iff hc.isCompact.measurableSet).mpr
    ((hf.mul_continuous hg).integrableOn_isCompact hc.isCompact)
  apply h.congr
  filter_upwards with z
  by_cases hz : z ∈ tsupport g
  · exact indicator_of_mem hz _
  rw [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz, mul_zero]

variable {f : ℂ → ℂ} {p q : Plane}

private theorem product_deriv (h : ∀ z, ‖z‖ ≠ 1 → ContDiffAt ℝ 1 f z)
    (hl : LocallyIntegrable f volume) (hp : p =ᵐ[volume] dz f) (hq : q =ᵐ[volume] dbar f)
    (u : Test) (v : ℂ) : Integrable (fun z => fderiv ℝ (f * u.val) z v) := by
  have hu := mul_integrable hl (smooth_D v u).continuous (compact_D v u)
  have hd : LocallyIntegrable (fun z => fderiv ℝ f z v) volume :=
    ((Lp.memLp _).ae_eq (direction_ae v hp hq)).locallyIntegrable (by norm_num)
  refine (hu.add (mul_integrable hd (smooth u).continuous (compact u))).congr ?_
  filter_upwards [ae_norm_ne 1] with z hz
  rw [fderiv_mul ((h z hz).differentiableAt one_ne_zero)
    ((smooth u).differentiable (by simp) z)]
  change f z * D v u z + fderiv ℝ f z v * u.val z = f z * D v u z + u.val z * fderiv ℝ f z v
  rw [mul_comm (fderiv ℝ f z v)]

private def dual (u : Test) (v : ℂ) : Test :=
  ⟨conjCLE ∘ D v u, conjCLE.contDiff.comp (smooth_D v u),
    (compact_D v u).comp_left (map_zero conjCLE)⟩

private theorem dual_deriv (u : Test) (v w z : ℂ) :
    fderiv ℝ (dual u v).val z w = conj (fderiv ℝ (fderiv ℝ u.val) z w v) := by
  let L := ContinuousLinearMap.apply ℝ ℂ v
  have hd := (smooth u).fderiv_right (m := ∞) (by simp)
  change fderiv ℝ (conjCLE ∘ L ∘ fderiv ℝ u.val) z w = _
  rw [fderiv_comp _ conjCLE.differentiableAt
      (L.differentiableAt.comp z (hd.differentiable (by simp) z)),
    fderiv_comp _ L.differentiableAt (hd.differentiable (by simp) z),
    ContinuousLinearMap.fderiv, ContinuousLinearEquiv.fderiv]
  rfl

theorem weak_compatible (h : ∀ z, ‖z‖ ≠ 1 → ContDiffAt ℝ 1 f z)
    (hm : Matches f) (hl : LocallyIntegrable f volume)
    (hp : p =ᵐ[volume] dz f) (hq : q =ᵐ[volume] dbar f)
    (u : Test) : ⟪hol u, p⟫_ℂ = ⟪anti u, q⟫_ℂ := by
  have ht (v w : ℂ) : (∫ z, fderiv ℝ (f * (dual u v).val) z w) = 0 :=
    green (fun z hz => (h z hz).mul ((smooth (dual u v)).of_le (by simp)).contDiffAt)
      (hm.mul (smooth _).continuous (compact (dual u v))) (compact _).mul_left w
      (product_deriv h hl hp hq _ w)
  rw [← sub_eq_zero, L2.inner_def, L2.inner_def, ← integral_sub
    (L2.integrable_inner (hol u) p) (L2.integrable_inner (anti u) q)]
  refine Eq.trans ?_ (show 2 * I * ((∫ z, fderiv ℝ (f * (dual u I).val) z 1) -
      ∫ z, fderiv ℝ (f * (dual u 1).val) z I) = 0 from by rw [ht, ht, sub_zero, mul_zero])
  rw [← integral_sub (product_deriv h hl hp hq _ _) (product_deriv h hl hp hq _ _),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hp, hq, hol_ae u, anti_ae u, ae_norm_ne 1] with z h₁ h₂ h₃ h₄ hz
  have hf := (h z hz).differentiableAt one_ne_zero
  rw [RCLike.inner_apply', RCLike.inner_apply', h₁, h₂, h₃, h₄,
    fderiv_mul hf ((smooth (dual u I)).differentiable (by simp) z),
    fderiv_mul hf ((smooth (dual u 1)).differentiable (by simp) z)]
  simp only [dz, dbar, map_sub, map_add, map_mul, conj_I, add_apply, smul_apply, smul_eq_mul,
    dual_deriv, (smooth u).contDiffAt.isSymmSndFDerivAt (by simp) (1 : ℂ) I]
  simp only [dual, Function.comp_apply, conjCLE_apply, D]
  ring

end WP.Analysis.PlanarRegularity.Beltrami
