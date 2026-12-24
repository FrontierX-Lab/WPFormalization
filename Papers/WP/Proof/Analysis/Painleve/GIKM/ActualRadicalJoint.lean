import Papers.WP.Proof.Analysis.Painleve.GIKM.WeightedPairTaylor
import Papers.WP.Proof.Analysis.Painleve.CCH.NativeBorelLocalForm

/-! A single actual fractional pair retains both its true Volterra ODE and
its identification with the original primitive and Borel function. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric MeasureTheory Filter
open WP.External.PainleveAnalytic
open scoped Topology

theorem exists_nativeBorelPrimitive_joint_radical :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧ ∃ A B : ℂ → ℂ,
      AnalyticOnNhd ℂ A (ball (0 : ℂ) ρ) ∧ AnalyticOnNhd ℂ B (ball (0 : ℂ) ρ) ∧
      (∀ z ∈ ball (0 : ℂ) ρ, HasDerivAt A (pairAInput nativeBorelPairKernel A z) z) ∧
      EqOn nativeBorelLocalQ (pairComplexValue ρ A B)
        (Complex.slitPlane ∩ ball (0 : ℂ) ρ) := by
  obtain ⟨ρ, hρ, hρq, A, B, hAc, hBc, hAa, hBa, hanchor, hAd, hBd⟩ :=
    exists_nativeBorel_analytic_pair
  have hρ1 : ρ ≤ 1 := by linarith
  have hker : ContinuousOn nativeBorelPairKernel
      (closedBall (0 : ℂ) (2 * ρ)) :=
    nativeBorelPairKernel_analytic_closedHalfBall.continuousOn.mono
      (closedBall_subset_closedBall (by linarith))
  have hm (x : ℝ) (hx : x ∈ Icc (ρ / 2) ρ) : 1 - (x : ℂ) ∈ borelSlit :=
    nativeBorel_real_local_mem hρq (by linarith [hx.1]) hx.2
  have hrealcont : ContinuousOn (fun t : ℝ => nativeBorelLocalQ (t : ℂ))
      (Icc (ρ / 2) ρ) :=
    nativeBorelPrimitiveQ_analytic.continuousOn.comp (by fun_prop) hm
  have hrealderiv : DifferentiableOn ℝ (fun t : ℝ => nativeBorelLocalQ (t : ℂ))
      (Ioo (ρ / 2) ρ) := by
    intro x hx
    exact (nativeBorelLocalQ_hasDerivAt (hm x ⟨hx.1.le, hx.2.le⟩)).comp_ofReal.differentiableAt
      |>.differentiableWithinAt
  have hpcont : ContinuousOn (pairRealValue ρ A B) (Icc (ρ / 2) ρ) :=
    (pairRealValue_continuousOn hρ.le hAc hBc).mono (Icc_subset_Icc (half_pos hρ).le le_rfl)
  have hpderiv : DifferentiableOn ℝ (pairRealValue ρ A B) (Ioo (ρ / 2) ρ) := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hxm : (x : ℂ) ∈ ball (0 : ℂ) ρ := by
      simpa only [mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hx0] using hx.2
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
  refine ⟨ρ, hρ, hρq, A, B, hAa, hBa, hAd, ?_⟩
  apply pairDomain_eqOn_of_real_interval hρ hδ hδρ
    (nativeBorelLocalQ_analytic_on_pair_domain hρ1) (pairComplexValue_analytic hAa hBa)
  intro x hx
  rw [pairComplexValue_ofReal (by linarith [hx.1] : 0 ≤ x)]
  exact he hx


def jointRadicalCoefficient (ρ : ℝ) (A : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(A z / 2 + z * deriv A z) / (Real.sqrt ρ : ℂ)

/-- The same A has the actual fractional ODE and the actual singular Borel
coefficient; this strengthens the old existential without assuming a match. -/
theorem exists_nativeBorel_joint_local :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧ ∃ A β : ℂ → ℂ,
      AnalyticOnNhd ℂ A (ball (0 : ℂ) ρ) ∧
      AnalyticOnNhd ℂ β (ball (0 : ℂ) ρ) ∧ A 0 ≠ 0 ∧
      (∀ z ∈ ball (0 : ℂ) ρ, HasDerivAt A (pairAInput nativeBorelPairKernel A z) z) ∧
      (∀ z ∈ Complex.slitPlane ∩ ball (0 : ℂ) ρ,
        slitBorelH (1 - z) = (Complex.sqrt z)⁻¹ * jointRadicalCoefficient ρ A z + β z) := by
  obtain ⟨ρ, hρ, hρq, A, B, hA, hB, hAd, heq⟩ := exists_nativeBorelPrimitive_joint_radical
  let C := jointRadicalCoefficient ρ A
  let β : ℂ → ℂ := fun z => -deriv B z
  have hC : AnalyticOnNhd ℂ C (ball (0 : ℂ) ρ) :=
    ((hA.div_const.add (analyticOnNhd_id.mul hA.deriv)).neg).div_const
  have hβ : AnalyticOnNhd ℂ β (ball (0 : ℂ) ρ) := hB.deriv.neg
  have he (z : ℂ) (hz : z ∈ Complex.slitPlane ∩ ball (0 : ℂ) ρ) :
      slitBorelH (1 - z) = (Complex.sqrt z)⁻¹ * C z + β z := by
    have hg : nativeBorelLocalQ =ᶠ[𝓝 z] pairComplexValue ρ A B := by
      filter_upwards [(Complex.isOpen_slitPlane.inter isOpen_ball).mem_nhds hz] with w hw
      exact heq hw
    have hsq := complexSqrt_sq z
    have hz0 := Complex.slitPlane_ne_zero hz.1
    have hs0 : Complex.sqrt z ≠ 0 := by
      intro hh
      rw [hh, zero_pow (by norm_num)] at hsq
      exact hz0 hsq.symm
    have hρ0 : (Real.sqrt ρ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hρ).ne'
    have hactual := nativeBorelLocalQ_hasDerivAt
      (pair_local_domain_mem_borelSlit (by linarith : ρ ≤ 1) hz)
    have hcand := pairComplexValue_hasDerivAt (ρ := ρ) hz.1
      (hA _ hz.2).differentiableAt (hB _ hz.2).differentiableAt
    have hder := hactual.deriv.symm.trans (hg.deriv_eq.trans hcand.deriv)
    rw [neg_eq_iff_eq_neg.mp hder]
    dsimp [C, jointRadicalCoefficient, β]
    field_simp
    ring_nf
    rw [hsq]
    ring
  have hC0 := nativeBorel_radical_coefficient_ne_zero hρ hC hβ he
  have hA0 : A 0 ≠ 0 := by
    intro ha0
    apply hC0
    simp [C, jointRadicalCoefficient, ha0]
  exact ⟨ρ, hρ, hρq, A, β, hA, hβ, hA0, hAd, he⟩

end WP.Analysis.PainleveBorel
