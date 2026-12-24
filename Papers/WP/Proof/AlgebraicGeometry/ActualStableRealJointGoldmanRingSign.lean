import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRingVariation

/-! An annular shear of degree minus one forces a negative signed Jacobian. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology ContDiff
namespace WP.Analysis.PlanarRegularity.Annulus

local notation "U" => (Icc (0 : ℝ) 1)
local notation "S" => (ℝ × ℝ)
variable {a b r x : ℝ} {f g : S → ℝ}

private theorem boundary {u : ℝ} (hg : onStrip a b g) (hr : r ∈ Icc a b)
    (he : ∀ t ∈ U, f (r, t) = u) (hp : g (r, 1) = g (r, 0) - 1) :
    loop f g r = -u := by
  have ht : (∫ t in (0 : ℝ)..1, dt g (r, t)) = g (r, 1) - g (r, 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (hg.derivative hr)
      (slice hg.angular hr).intervalIntegrable
  have hi : loop f g r = ∫ t in (0 : ℝ)..1, u * dt g (r, t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact congrArg (· * dt g (r, t)) (he t ht)
  rw [hi, intervalIntegral.integral_const_mul, ht, hp]
  ring

theorem annulus_negative {c d : ℝ} (hab : a < b) (hcd : c < d) (ℓ T : S → ℝ)
    (h : ∀ z ∈ Icc a b ×ˢ U, ContDiffAt ℝ 1 ℓ z ∧ ContDiffAt ℝ 1 T z)
    (hp : ∀ u ∈ Icc a b, ℓ (u, 1) = ℓ (u, 0) ∧ T (u, 1) = T (u, 0) - 1)
    (he : ∀ t ∈ U, ℓ (a, t) ≤ c ∧ d ≤ ℓ (b, t)) :
    ∃ z ∈ Ioo a b ×ˢ Ioo (0 : ℝ) 1,
      fderiv ℝ ℓ z (1, 0) * fderiv ℝ T z (0, 1) -
        fderiv ℝ ℓ z (0, 1) * fderiv ℝ T z (1, 0) < 0 := by
  let χ := fun t => Real.smoothTransition ((t - c) / (d - c))
  have hχ : ContDiff ℝ 1 χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχ' : Monotone χ := fun _ _ h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right h c) (sub_nonneg.mpr hcd.le))
  have hf : onStrip a b (χ ∘ ℓ) := fun z hz => hχ.contDiffAt.comp z (h z hz).1
  have hg : onStrip a b T := fun z hz => (h z hz).2
  have ha : loop (χ ∘ ℓ) T a = -0 :=
    boundary hg (left_mem_Icc.mpr hab.le) (fun t ht => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (he t ht).1) (sub_nonneg.mpr hcd.le)))
        (hp a (left_mem_Icc.mpr hab.le)).2
  have hb : loop (χ ∘ ℓ) T b = -1 :=
    boundary hg (right_mem_Icc.mpr hab.le) (fun t ht => Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.mpr hcd)).mpr (sub_le_sub_right (he t ht).2 c)))
        (hp b (right_mem_Icc.mpr hab.le)).2
  obtain ⟨z, hz, hs⟩ := negative_between hab hf hg
    (fun r hr => ⟨congrArg χ (hp r hr).1, (hp r hr).2⟩) (by rw [ha, hb]; norm_num)
  refine ⟨z, hz, ?_⟩
  have hz' : z ∈ strip a b := ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have ht := ((hχ.differentiable one_ne_zero (ℓ z)).hasDerivAt.hasFDerivAt).comp z
    ((h z hz').1.differentiableAt one_ne_zero).hasFDerivAt
  have hm : wedge (χ ∘ ℓ) T z = deriv χ (ℓ z) * wedge ℓ T z := by
    simp only [wedge, dr, dt, ht.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  rw [hm] at hs
  exact lt_of_not_ge fun h => hs.not_ge (mul_nonneg hχ'.deriv_nonneg h)

end WP.Analysis.PlanarRegularity.Annulus
