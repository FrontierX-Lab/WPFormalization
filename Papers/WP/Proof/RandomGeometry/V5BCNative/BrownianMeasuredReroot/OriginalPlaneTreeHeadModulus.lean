import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeExcursionModulus
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.NormalizedFiniteSnake

/-! Conditional label regularity at all exponents strictly below one
quarter, retaining the given continuous version. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal unitInterval
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
open WP.V5.Brownian.TangentCoding

private theorem variance_le {T : ℝ} {K β : ℝ≥0} {e : C(ℝ, ℝ)}
    (he : HolderOnWith K β e (Icc 0 T)) (s t : Icc 0 T) :
    ((e s + e t - 2 * finiteLifetimeCovariance e s t).toNNReal : ℝ≥0∞) ≤
      (2 * K : ℝ≥0) * edist s t ^ (β : ℝ) := by
  have hCompact : IsCompact (e '' uIcc (s : ℝ) (t : ℝ)) := isCompact_uIcc.image e.continuous
  obtain ⟨u, hu, hMin⟩ := hCompact.sInf_mem (nonempty_uIcc.image e)
  have hInf : finiteLifetimeCovariance e s t = e u := hMin.symm
  have huT : u ∈ Icc 0 T := uIcc_subset_Icc s.property t.property hu
  have hs : e u ≤ e s := by
    rw [← hInf]
    exact csInf_le hCompact.bddBelow ⟨s, left_mem_uIcc, rfl⟩
  have ht : e u ≤ e t := by
    rw [← hInf]
    exact csInf_le hCompact.bddBelow ⟨t, right_mem_uIcc, rfl⟩
  have hds : edist (s : ℝ) u ≤ edist s t := by
    simpa only [edist_dist, Subtype.dist_eq] using
      ENNReal.ofReal_le_ofReal (Real.dist_left_le_of_mem_uIcc hu)
  have hdt : edist (t : ℝ) u ≤ edist s t := by
    rw [edist_comm (t : ℝ) u]
    simpa only [edist_dist, Subtype.dist_eq] using
      ENNReal.ofReal_le_ofReal (Real.dist_right_le_of_mem_uIcc hu)
  have h₁ := he.edist_le_of_le s.property huT hds
  have h₂ := he.edist_le_of_le t.property huT hdt
  rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs)] at h₁
  rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht)] at h₂
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by linarith only [hInf, hs, ht]), hInf,
    show e s + e t - 2 * e u = (e s - e u) + (e t - e u) by ring,
    ENNReal.ofReal_add (sub_nonneg.mpr hs) (sub_nonneg.mpr ht),
    ENNReal.coe_mul, ENNReal.coe_ofNat, two_mul, add_mul]
  exact add_le_add h₁ h₂


private theorem kernel_increments (e : FiniteSnakeHolderLifetime 1) (s t : I) :
    HasLaw (fun z : C(ℝ, ℝ) => z (s : ℝ) - z (t : ℝ))
      (gaussianReal 0 (e.val s + e.val t - 2 * finiteLifetimeCovariance e.val s t).toNNReal)
      (finiteSnakeRealLabelKernel zero_le_one e) := by
  obtain ⟨hG, hM, hC⟩ := finiteSnakeRealLabelKernel_moments zero_le_one e
  have hs := (hG.hasGaussianLaw_eval s).memLp_two
  have ht := (hG.hasGaussianLaw_eval t).memLp_two
  have hSub := hG.hasGaussianLaw_fun_sub (s := s) (t := t)
  refine ⟨hSub.aemeasurable, ?_⟩
  rw [hSub.map_eq_gaussianReal, integral_sub (hG.hasGaussianLaw_eval s).integrable
    (hG.hasGaussianLaw_eval t).integrable, hM _ s.property, hM _ t.property, sub_self]
  congr 2
  rw [← covariance_self hSub.aemeasurable, covariance_fun_sub_fun_sub hs ht hs ht,
    covariance_comm (fun z : C(ℝ, ℝ) => z (t : ℝ)) (fun z => z (s : ℝ)),
    hC _ s.property _ s.property, hC _ s.property _ t.property, hC _ t.property _ t.property]
  have hDiag (u : ℝ) : finiteLifetimeCovariance e.val u u = e.val u := by
    change sInf (e.val '' uIcc u u) = e.val u
    rw [uIcc_self, image_singleton, csInf_singleton]
  rw [hDiag, hDiag]
  ring

theorem ae_kernel_holder (e : FiniteSnakeHolderLifetime 1) {p K β : ℝ≥0}
    (he : HolderOnWith K p e.val (Icc 0 1)) (hb : 0 < β) (hp : 2 * β < p) :
    ∀ᵐ z : C(ℝ, ℝ) ∂finiteSnakeRealLabelKernel zero_le_one e,
      ∃ C : ℝ≥0, HolderOnWith C β (z : ℝ → ℝ) (Icc 0 1) := by
  let f (s : ℝ≥0) := projIcc 0 1 zero_le_one (s : ℝ)
  let F := fun (s : ℝ≥0) (z : C(ℝ, ℝ)) => z (f s)
  have hc : ∀ z, Continuous (fun s => F s z) := by
    intro z
    exact z.continuous.comp
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_subtype_val))
  have hvar (s t : ℝ≥0) : ∃ v : ℝ≥0,
      HasLaw (fun z => F s z - F t z) (gaussianReal 0 v)
        (finiteSnakeRealLabelKernel zero_le_one e) ∧
      (v : ℝ≥0∞) ≤ (2 * K : ℝ≥0) * edist s t ^ (p : ℝ) := by
    refine ⟨_, kernel_increments e (f s) (f t), (variance_le he (f s) (f t)).trans ?_⟩
    have hTime : edist (f s) (f t) ≤ edist s t := by
      simpa only [f, ENNReal.coe_one, one_mul, NNReal.isometry_coe.edist_eq] using
        (LipschitzWith.projIcc (zero_le_one : (0 : ℝ) ≤ 1)).edist_le_mul (s : ℝ) (t : ℝ)
    gcongr
  have h := ae_holder_gaussian (F := F) (μ := finiteSnakeRealLabelKernel zero_le_one e)
    (fun s => ContinuousMap.measurable_eval (f s : ℝ)) hc hvar hb hp
  filter_upwards [h] with z hz
  obtain ⟨C, hC⟩ := hz
  refine ⟨C, ?_⟩
  intro x hx y hy
  have hTime (u : ℝ) (hu : u ∈ Icc 0 1) : u.toNNReal ∈ Icc (0 : ℝ≥0) 1 :=
    ⟨bot_le, by exact_mod_cast (show (u.toNNReal : ℝ) ≤ 1 by
      rw [Real.coe_toNNReal _ hu.1]; exact hu.2)⟩
  have hv := hC.edist_le (hTime x hx) (hTime y hy)
  have hEq (u : ℝ) (hu : u ∈ Icc 0 1) : (f u.toNNReal : ℝ) = u := by
    unfold f
    rw [Real.coe_toNNReal _ hu.1, coe_projIcc, min_eq_right hu.2, max_eq_right hu.1]
  unfold F at hv
  rw [hEq _ hx, hEq _ hy, ← NNReal.isometry_coe.edist_eq, Real.coe_toNNReal _ hx.1,
    Real.coe_toNNReal _ hy.1] at hv
  exact hv

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
