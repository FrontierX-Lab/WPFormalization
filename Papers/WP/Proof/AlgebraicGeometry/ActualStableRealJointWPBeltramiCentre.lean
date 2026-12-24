import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiSmoothDisk

/-! The density at the origin is smooth independently of the choice of phase. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {H : E → ℂ → ℂ} {r : ℝ}

theorem centre_square (hr : 0 < r)
    (hH : ∀ᶠ y in 𝓝 x, H y 0 = 0 ∧ deriv (H y) 0 ≠ 0 ∧
      ∀ z ∈ ball (0 : ℂ) r, DifferentiableAt ℂ (H y) z)
    (h : ∀ᶠ v in 𝓝 (x, (0 : ℂ)),
      ContDiffAt ℝ ∞ (fun v : E × ℂ => phase (H v.1) * H v.1 v.2) v) :
    ContDiffAt ℝ ∞ (fun y => ‖deriv (H y) 0‖ ^ 2) x := by
  let K (y : E) (z : ℂ) := phase (H y) * H y z
  have hf : ContDiffAt ℝ ∞ (Function.uncurry K) (x, 0) := h.self_of_nhds
  have ht : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (K y) 0) x :=
    hf.fderiv (f := K) (g := fun _ => 0) contDiffAt_const (by simp)
  have ha : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (K y) 0 1) x :=
    ht.clm_apply contDiffAt_const
  apply (ha.norm_sq ℂ).congr_of_eventuallyEq
  filter_upwards [hH] with y hy
  have hd := (hy.2.2 0 (mem_ball_self hr)).hasDerivAt.const_mul (phase (H y))
  have he : fderiv ℝ (K y) 0 1 = phase (H y) * deriv (H y) 0 := by
    rw [show fderiv ℝ (K y) 0 = _ from (hd.hasFDerivAt.restrictScalars ℝ).fderiv]
    exact one_smul ℂ _
  have hn : scale (H y) ≠ 0 := (map_ne_zero conj).mpr hy.2.1
  have hu : ‖phase (H y)‖ = 1 := by
    rw [phase, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)
  rw [he, norm_mul, hu, one_mul]

theorem centre_density (hr : 0 < r)
    (hH : ∀ᶠ y in 𝓝 x, H y 0 = 0 ∧ deriv (H y) 0 ≠ 0 ∧
      ∀ z ∈ ball (0 : ℂ) r, DifferentiableAt ℂ (H y) z)
    (h : ∀ᶠ v in 𝓝 (x, (0 : ℂ)),
      ContDiffAt ℝ ∞ (fun v : E × ℂ => phase (H v.1) * H v.1 v.2) v) :
    ∃ f : E → ℝ, ContDiffAt ℝ ∞ f x ∧
      ∀ᶠ y in 𝓝 x, f y = ‖deriv (H y) 0‖ ^ 2 ∧ 0 < f y := by
  refine ⟨_, centre_square hr hH h, ?_⟩
  filter_upwards [hH] with y hy
  exact ⟨rfl, sq_pos_of_pos (norm_pos_iff.mpr hy.2.1)⟩

end WP.Analysis.PlanarRegularity.Beltrami
