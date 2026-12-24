module

public import Papers.WP.Proof.Analysis.PlanarRegularity.CauchyKernel
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Right inversion of the inhomogeneous Cauchy–Riemann derivative on
compactly supported tests. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Complex Filter Set MeasureTheory
open scoped Topology Convolution

namespace WP.Analysis.PlanarRegularity

private abbrev complexMul : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ

private theorem continuous_direction {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (v : ℂ) :
    Continuous (fun z => fderiv ℝ g z v) :=
  (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem compact_dbar {g : ℂ → ℂ} (hg : HasCompactSupport g) :
    HasCompactSupport (dbar g) := by
  have h₁ : HasCompactSupport (fun x => fderiv ℝ g x 1) :=
    (hg.fderiv ℝ).comp_left (map_zero (ContinuousLinearMap.apply ℝ ℂ 1))
  have hI : HasCompactSupport (fun x => fderiv ℝ g x I) :=
    (hg.fderiv ℝ).comp_left (map_zero (ContinuousLinearMap.apply ℝ ℂ I))
  exact h₁.add (hI.mul_left (f := fun _ => I))

private theorem continuous_dbar {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) :
    Continuous (dbar g) :=
  (continuous_direction hg 1).add (continuous_const.mul (continuous_direction hg I))

private theorem dbar_convolution {f g : ℂ → ℂ} (hf : LocallyIntegrable f volume)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (z : ℂ) :
    dbar (f ⋆[complexMul] g) z = ∫ t, f t * dbar g (z - t) := by
  have h := hgc.hasFDerivAt_convolution_right complexMul hf hg z
  have hi := (hgc.fderiv ℝ).convolutionExists_right (complexMul.precompR ℂ) hf
    (hg.continuous_fderiv one_ne_zero) z
  unfold dbar
  rw [h.fderiv]
  change ((∫ t, (complexMul.precompR ℂ) (f t) (fderiv ℝ g (z-t))) 1) +
    I * ((∫ t, (complexMul.precompR ℂ) (f t) (fderiv ℝ g (z-t))) I) = _
  rw [ContinuousLinearMap.integral_apply hi, ContinuousLinearMap.integral_apply hi]
  have hAt (v : ℂ) := hi.apply_continuousLinearMap v
  rw [← integral_const_mul, ← integral_add (hAt 1) ((hAt I).const_mul I)]
  apply integral_congr_ae
  filter_upwards with t
  change f t * fderiv ℝ g (z - t) 1 + I * (f t * fderiv ℝ g (z - t) I) = _
  ring

private theorem integral_dbar_transfer {f g : ℂ → ℂ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (z : ℂ) :
    (∫ t, f t * dbar g (z - t)) = ∫ t, dbar f t * g (z - t) := by
  let q (t : ℂ) := g (z-t)
  have hq : ContDiff ℝ 1 q := hg.comp (contDiff_const.sub contDiff_id)
  have hqc : HasCompactSupport q := hgc.comp_homeomorph (Homeomorph.subLeft z)
  have hfDiff := hf.differentiable one_ne_zero
  have hqDiff := hq.differentiable one_ne_zero
  have hqD (t v : ℂ) : fderiv ℝ q t v = - fderiv ℝ g (z-t) v := by
    have hV : HasFDerivAt (fun t : ℂ => z - t) (-(ContinuousLinearMap.id ℝ ℂ)) t :=
      (hasFDerivAt_id t).const_sub z
    have hFD : HasFDerivAt q ((fderiv ℝ g (z-t)).comp (-(ContinuousLinearMap.id ℝ ℂ))) t :=
      (hg.differentiable one_ne_zero (z-t)).hasFDerivAt.comp t hV
    rw [hFD.fderiv]
    simp
  have compact_deriv (v : ℂ) : HasCompactSupport (fun t => fderiv ℝ q t v) :=
    (hqc.fderiv ℝ).comp_left (map_zero (ContinuousLinearMap.apply ℝ ℂ v))
  have hfg : Integrable (fun t => f t * q t) :=
    (hf.continuous.mul hq.continuous).integrable_of_hasCompactSupport hqc.mul_left
  have hDf (v : ℂ) : Integrable (fun t => fderiv ℝ f t v * q t) :=
    ((continuous_direction hf v).mul hq.continuous).integrable_of_hasCompactSupport hqc.mul_left
  have hDq (v : ℂ) : Integrable (fun t => f t * fderiv ℝ q t v) :=
    (hf.continuous.mul (continuous_direction hq v)).integrable_of_hasCompactSupport
      (compact_deriv v).mul_left
  have ibp (v : ℂ) :
      (∫ t, f t * fderiv ℝ g (z-t) v) = ∫ t, fderiv ℝ f t v * q t := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hDf v) (hDq v) hfg
      (fun x _ => hfDiff x) (fun x _ => hqDiff x)
    simp_rw [hqD, mul_neg, integral_neg] at h
    exact neg_injective h
  have hi (v : ℂ) : Integrable (fun t => f t * fderiv ℝ g (z-t) v) := by
    apply (hDq v).neg.congr
    filter_upwards with t
    change -(f t * fderiv ℝ q t v) = _
    rw [hqD, mul_neg, neg_neg]
  calc
    (∫ t, f t * dbar g (z - t)) =
        ∫ t, f t * fderiv ℝ g (z - t) 1 + I * (f t * fderiv ℝ g (z - t) I) := by
      apply integral_congr_ae (Eventually.of_forall fun t => ?_)
      unfold dbar
      ring
    _ = (∫ t, fderiv ℝ f t 1 * q t) + I * ∫ t, fderiv ℝ f t I * q t := by
      rw [integral_add (hi 1) ((hi I).const_mul I), integral_const_mul, ibp 1, ibp I]
    _ = ∫ t, dbar f t * g (z-t) := by
      rw [← integral_const_mul, ← integral_add (hDf 1) ((hDf I).const_mul I)]
      apply integral_congr_ae (Eventually.of_forall fun t => ?_)
      unfold dbar q
      ring

private theorem tends_regularized_pair {g : ℂ → ℂ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (z : ℂ) :
    Tendsto (fun ε : ℝ => ∫ t, cauchyKernelRegularized ε t * g (z-t)) (𝓝[>] 0)
      (𝓝 (∫ t, cauchyKernel t * g (z-t))) := by
  let q (t : ℂ) := g (z - t)
  let S := tsupport q
  have hq : Continuous q := hg.comp (continuous_const.sub continuous_id)
  have hc : IsCompact S := hgc.comp_homeomorph (Homeomorph.subLeft z)
  obtain ⟨M, hbound⟩ := hc.exists_bound_of_continuousOn hq.continuousOn
  have hi : Integrable (S.indicator (fun t => M * ‖t‖⁻¹)) := by
    rw [integrable_indicator_iff hc.measurableSet]
    change Integrable (fun t => M * ‖t‖⁻¹) (volume.restrict S)
    have hi := (locallyIntegrable_cauchyKernel.integrableOn_isCompact hc).norm
    simpa only [cauchyKernel, norm_inv] using hi.const_mul M
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun ε t => cauchyKernelRegularized ε t * q t)
    (f := fun t => cauchyKernel t * q t)
    (S.indicator (fun t => M * ‖t‖⁻¹)) ?_ ?_ hi ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ((contDiff_cauchyKernelRegularized (ne_of_gt hε)).continuous.mul hq).aestronglyMeasurable
  · apply Eventually.of_forall
    intro ε
    filter_upwards with t
    by_cases h : t ∈ S
    · rw [indicator_of_mem h, norm_mul, mul_comm M]
      exact mul_le_mul (norm_regularized_le ε t) (hbound t h)
        (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))
    · have hzero : q t = 0 := image_eq_zero_of_notMem_tsupport h
      simp [indicator_of_notMem h, hzero]
  · filter_upwards with t
    exact ((tendsto_regularized t).mono_left nhdsWithin_le_nhds).mul_const (q t)

private theorem rescaled_density {ε : ℝ} (hε : 0 < ε) (g : ℂ → ℂ) (z : ℂ) :
    (∫ t, dbar (cauchyKernelRegularized ε) t * g (z-t)) =
      ∫ t, cauchyDensity t • g (z - ε • t) := by
  let F (t : ℂ) := dbar (cauchyKernelRegularized ε) t * g (z-t)
  change (∫ t, F t) = _
  have hF (t : ℂ) : ε ^ 2 • F (ε • t) = cauchyDensity t • g (z - ε • t) := by
    have hD : 0 < 1 + normSq t := by have h := normSq_nonneg t; linarith
    have hnorm : normSq (ε • t) = ε ^ 2 * normSq t := by
      rw [normSq_eq_norm_sq, norm_smul, Real.norm_of_nonneg hε.le, mul_pow, normSq_eq_norm_sq]
    unfold F cauchyDensity
    rw [dbar_cauchyKernelRegularized hε.ne', hnorm]
    rw [← Complex.real_smul, smul_smul]
    congr 1
    rw [show ε ^ 2 * normSq t + ε ^ 2 = ε ^ 2 * (1 + normSq t) by ring, mul_pow]
    field_simp [hε.ne', hD.ne']
  calc
    (∫ t, F t) = ε ^ 2 • ∫ t, F (ε • t) := by
      rw [Measure.integral_comp_smul_of_nonneg volume F ε (hR := hε.le), Complex.finrank_real_complex,
        smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hε.ne'), one_smul]
    _ = ∫ t, cauchyDensity t • g (z - ε • t) := by
      rw [← integral_smul]
      exact integral_congr_ae (Eventually.of_forall hF)

private theorem tends_rescaled_density {g : ℂ → ℂ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (z : ℂ) :
    Tendsto (fun ε : ℝ => ∫ t, dbar (cauchyKernelRegularized ε) t * g (z-t)) (𝓝[>] 0)
      (𝓝 ((∫ t : ℂ, cauchyDensity t) • g z)) := by
  obtain ⟨M, hMbound⟩ := hgc.exists_bound_of_continuous hg
  have hi : Integrable (fun t => M * cauchyDensity t) := integrable_cauchyDensity.const_mul M
  have hLimit : Tendsto (fun ε : ℝ => ∫ t, cauchyDensity t • g (z - ε • t)) (𝓝[>] 0)
      (𝓝 (∫ t : ℂ, cauchyDensity t • g z)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun ε t => cauchyDensity t • g (z - ε • t))
      (f := fun t => cauchyDensity t • g z) (fun t => M * cauchyDensity t) ?_ ?_ hi ?_
    · apply Eventually.of_forall
      intro ε
      have hCont : Continuous (fun t : ℂ => z - ε • t) := by fun_prop
      exact (continuous_cauchyDensity.smul (hg.comp hCont)).aestronglyMeasurable
    · apply Eventually.of_forall
      intro ε
      filter_upwards with t
      rw [norm_smul, Real.norm_of_nonneg (cauchyDensity_pos t).le, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hMbound _) (cauchyDensity_pos t).le
    · filter_upwards with t
      have h : Tendsto (fun ε : ℝ => z - ε • t) (𝓝 0) (𝓝 z) := by
        simpa only [zero_smul, sub_zero] using
          (show ContinuousAt (fun ε : ℝ => z - ε • t) 0 by fun_prop).tendsto
      exact ((hg.continuousAt.tendsto.comp h).mono_left nhdsWithin_le_nhds).const_smul _
  rw [integral_smul_const] at hLimit
  apply hLimit.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (rescaled_density hε g z).symm

/-- A compactly supported smoothness class admits a right inverse on the
whole plane of the scaled antiholomorphic derivative. -/
theorem exists_dbar_eq {g : ℂ → ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hg : ContDiff ℝ k g) (hgc : HasCompactSupport g) :
    ∃ f : ℂ → ℂ, ContDiff ℝ k f ∧ dbar f = g := by
  let m := ∫ t : ℂ, cauchyDensity t
  have hm : 0 < m := cauchyDensity_integral_pos
  let f := cauchyKernel ⋆[complexMul] g
  have hf : ContDiff ℝ k f :=
    hgc.contDiff_convolution_right complexMul locallyIntegrable_cauchyKernel hg
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast hk)
  have he (z : ℂ) : dbar f z = m • g z := by
    rw [dbar_convolution locallyIntegrable_cauchyKernel hg₁ hgc z]
    have hL := tends_regularized_pair (continuous_dbar hg₁) (compact_dbar hgc) z
    have hR := tends_rescaled_density hg₁.continuous hgc z
    apply tendsto_nhds_unique hL
    apply hR.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (integral_dbar_transfer ((contDiff_cauchyKernelRegularized hε.ne').of_le (by simp))
      hg₁ hgc z).symm
  have hscaled : ContDiff ℝ k (m⁻¹ • f) := by
    rw [show (m⁻¹ • f) = fun z => m⁻¹ • f z by funext z; rfl]
    exact hf.const_smul m⁻¹
  refine ⟨m⁻¹ • f, hscaled, funext fun z => ?_⟩
  unfold dbar
  rw [fderiv_const_smul (hf.differentiable (by exact_mod_cast (Nat.ne_of_gt hk)) z) m⁻¹]
  simp only [ContinuousLinearMap.smul_apply, ← smul_add, mul_smul_comm]
  change m⁻¹ • dbar f z = g z
  rw [he, smul_smul, inv_mul_cancel₀ hm.ne', one_smul]

end WP.Analysis.PlanarRegularity
