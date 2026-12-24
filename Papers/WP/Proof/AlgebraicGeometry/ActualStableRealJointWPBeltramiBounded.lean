import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiTest

/-! The convolution of two square-integrable functions is uniformly bounded. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open scoped Convolution ENNReal
local notation "L" => (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)

def WeakHolomorphic (f : ℂ → ℂ) : Prop :=
  ∀ g : ℂ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∀ x : ℂ,
    (∫ t, ((fderiv ℝ g (x - t) 1 : ℂ) + I * (fderiv ℝ g (x - t) I : ℂ)) * f t) = 0

theorem convolution_bounded {f : ℂ → ℂ} (hf : MemLp f 2 volume)
    {g : ℂ → ℝ} (hg : MemLp g 2 volume) : Bornology.IsBounded (range (g ⋆[L] f)) := by
  have ha := hg.eLpNorm_lt_top
  have hb := hf.eLpNorm_lt_top
  refine isBounded_iff_forall_norm_le.mpr
    ⟨(‖L‖ₑ * eLpNorm g 2 volume * eLpNorm f 2 volume).toReal, ?_⟩
  rintro _ ⟨x, rfl⟩
  have he := enorm_convolution_le L (p := 2) (q := 2)
    hg.aestronglyMeasurable hf.aestronglyMeasurable x
  simpa using ENNReal.toReal_mono (by finiteness) he

theorem convolution_constant {f : ℂ → ℂ} (hf : MemLp f 2 volume)
    (hh : WeakHolomorphic f) {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (x y : ℂ) : (g ⋆[L] f) x = (g ⋆[L] f) y := by
  refine Differentiable.apply_eq_apply_of_bounded ?_
    (convolution_bounded hf (hg.continuous.memLp_of_hasCompactSupport hc)) _ _
  intro z
  have hl := hf.locallyIntegrable (by norm_num)
  have hd := hc.hasFDerivAt_convolution_right (L).flip hl (hg.of_le (by simp)) z
  rw [← convolution_flip]
  refine differentiableAt_of_dbar_eq_zero hd.differentiableAt ?_
  have he (a : ℂ) := convolution_precompR_apply (L).flip hl (hc.fderiv ℝ)
    (hg.continuous_fderiv (by simp)) z a
  have hi (a : ℂ) : Integrable (fun t => (L).flip (f t) (fderiv ℝ g (z - t) a)) := by
    have ht : HasCompactSupport (fun t => fderiv ℝ g t a) :=
      (hc.fderiv ℝ).comp_left (g := fun A : ℂ →L[ℝ] ℝ => A a) rfl
    exact ht.convolutionExists_right (L).flip hl
      ((hg.continuous_fderiv (by simp)).clm_apply continuous_const) z
  rw [dbar, hd.fderiv, he, he, convolution_def, convolution_def,
    ← integral_const_mul, ← integral_add (hi 1) ((hi I).const_mul I)]
  refine (integral_congr_ae ?_).trans (hh g hg hc z)
  filter_upwards with t
  change fderiv ℝ g (z - t) 1 • f t + I * (fderiv ℝ g (z - t) I • f t) = _
  rw [real_smul, real_smul, add_mul, mul_assoc]

end WP.Analysis.PlanarRegularity.Beltrami
