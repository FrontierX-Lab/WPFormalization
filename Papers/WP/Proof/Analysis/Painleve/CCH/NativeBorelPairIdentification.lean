import Papers.WP.Proof.Analysis.Painleve.CCH.NativeBorelPairSolution
import Papers.WP.Proof.Analysis.Painleve.CCH.NativeBorelRealCutoff
import Papers.WP.Proof.Analysis.Painleve.CCH.RealVolterraUniqueness
import Papers.WP.Proof.Analysis.Painleve.CCH.PairIdentity

/-! Identification of the actually constructed radical pair with the same
original Borel primitive, first by real Volterra uniqueness and then analytically. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric MeasureTheory
open WP.External.PainleveAnalytic

lemma nativeBorel_real_local_mem {ρ x : ℝ} (hρ : ρ < 1 / 4)
    (hx : 0 < x) (hxρ : x ≤ ρ) : 1 - (x : ℂ) ∈ borelSlit := by
  right
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
  rw [abs_lt]
  constructor <;> linarith

lemma nativeBorelLocalQ_real_deriv {ρ x : ℝ} (hρ : ρ < 1 / 4)
    (hx : 0 < x) (hxρ : x ≤ ρ) :
    deriv (fun t : ℝ => nativeBorelLocalQ (t : ℂ)) x = deriv nativeBorelLocalQ (x : ℂ) := by
  have hd := nativeBorelLocalQ_hasDerivAt (nativeBorel_real_local_mem hρ hx hxρ)
  exact hd.comp_ofReal.deriv.trans hd.deriv.symm

/-- This equality is on the entire actual local slit disk, not just the real
axis used to initialize the uniqueness argument. -/
theorem exists_nativeBorelPrimitive_radical_form :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧ ∃ A B : ℂ → ℂ,
      AnalyticOnNhd ℂ A (ball (0 : ℂ) ρ) ∧ AnalyticOnNhd ℂ B (ball (0 : ℂ) ρ) ∧
      EqOn nativeBorelLocalQ (pairComplexValue ρ A B) (Complex.slitPlane ∩ ball (0 : ℂ) ρ) := by
  obtain ⟨ρ, hρ, hρq, A, B, hAc, hBc, hAa, hBa, hanchor, hAd, hBd⟩ := exists_nativeBorel_analytic_pair
  have hρ1 : ρ ≤ 1 := by linarith
  have hker : ContinuousOn nativeBorelPairKernel (closedBall (0 : ℂ) (2 * ρ)) :=
    nativeBorelPairKernel_analytic_closedHalfBall.continuousOn.mono
      (closedBall_subset_closedBall (by linarith))
  have hm (x : ℝ) (hx : x ∈ Icc (ρ / 2) ρ) : 1 - (x : ℂ) ∈ borelSlit :=
    nativeBorel_real_local_mem hρq (by linarith [hx.1]) hx.2
  have hrealcont : ContinuousOn (fun t : ℝ => nativeBorelLocalQ (t : ℂ)) (Icc (ρ / 2) ρ) :=
    nativeBorelPrimitiveQ_analytic.continuousOn.comp (by fun_prop) hm
  have hrealderiv : DifferentiableOn ℝ (fun t : ℝ => nativeBorelLocalQ (t : ℂ)) (Ioo (ρ / 2) ρ) := by
    intro x hx
    exact (nativeBorelLocalQ_hasDerivAt (hm x ⟨hx.1.le, hx.2.le⟩)).comp_ofReal.differentiableAt.differentiableWithinAt
  have hpcont : ContinuousOn (pairRealValue ρ A B) (Icc (ρ / 2) ρ) :=
    (pairRealValue_continuousOn hρ.le hAc hBc).mono (Icc_subset_Icc (half_pos hρ).le le_rfl)
  have hpderiv : DifferentiableOn ℝ (pairRealValue ρ A B) (Ioo (ρ / 2) ρ) := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hxm : (x : ℂ) ∈ ball (0 : ℂ) ρ := by
      simpa only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0] using hx.2
    exact (pairRealValue_hasDerivAt hρ hx0 (hAa _ hxm).differentiableAt
      (hBa _ hxm).differentiableAt).differentiableAt.differentiableWithinAt
  have heanchor : nativeBorelLocalQ (ρ : ℂ) = pairRealValue ρ A B ρ := by
    rw [pairRealValue_anchor hρ.ne']
    exact hanchor.symm
  have heactual (t : ℝ) (ht : t ∈ Ioo (ρ / 2) ρ) :
      (2 - (t : ℂ)) * ((t : ℂ) * deriv (fun x : ℝ => nativeBorelLocalQ (x : ℂ)) t -
        (1 / 2 : ℂ) * nativeBorelLocalQ t) = nativeBorelPairForcing ρ t -
        (∫ s : ℝ in ρ..t, nativeBorelPairKernel ((s : ℂ) - t) * nativeBorelLocalQ s) -
        ((t : ℂ) / 2) * nativeBorelLocalQ t := by
    have ht0 : 0 < t := by linarith [ht.1]
    rw [nativeBorelLocalQ_real_deriv hρq ht0 ht.2.le]
    have he := nativeBorelLocalQ_real_cutoff_equation hρ hρq ht0 ht.2.le
    rw [complexSegmentIntegral_ofReal] at he
    exact he
  obtain ⟨δ, hδ, hδρ, he⟩ := realVolterra_local_uniqueness hρ hρq hker hrealcont hpcont
    hrealderiv hpderiv heanchor heactual
    (fun t ht => pairRealValue_volterra_equation hρ hρ1 hker hAc hBc hAa hBa hAd hBd
      (by linarith [ht.1]) ht.2)
  refine ⟨ρ, hρ, hρq, A, B, hAa, hBa, ?_⟩
  apply pairDomain_eqOn_of_real_interval hρ hδ hδρ
    (nativeBorelLocalQ_analytic_on_pair_domain hρ1) (pairComplexValue_analytic hAa hBa)
  intro x hx
  rw [pairComplexValue_ofReal (by linarith [hx.1] : 0 ≤ x)]
  exact he hx

end WP.Analysis.PainleveBorel
