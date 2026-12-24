import Papers.WP.Proof.Analysis.Painleve.Borel.GluedNativeAntiStokes
import Papers.WP.Proof.Analysis.Painleve.CCH.NativeBorelPairIdentification

/-! Differentiating the identified actual primitive gives the singular shape
of the same Borel function. The amplitude here has not yet been normalized. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric Filter
open scoped Topology

/-- The actual Borel function has analytic singular and regular coefficients
on a full disk around the first singularity. -/
theorem exists_nativeBorel_radical_form :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧ ∃ C β : ℂ → ℂ,
      AnalyticOnNhd ℂ C (ball (0 : ℂ) ρ) ∧ AnalyticOnNhd ℂ β (ball (0 : ℂ) ρ) ∧
      (∀ z ∈ Complex.slitPlane ∩ ball (0 : ℂ) ρ,
        slitBorelH (1 - z) = (Complex.sqrt z)⁻¹ * C z + β z) := by
  obtain ⟨ρ, hρ, hρq, A, B, hA, hB, heq⟩ := exists_nativeBorelPrimitive_radical_form
  let C : ℂ → ℂ := fun z => -(A z / 2 + z * deriv A z) / (Real.sqrt ρ : ℂ)
  let β : ℂ → ℂ := fun z => -deriv B z
  have hC : AnalyticOnNhd ℂ C (ball (0 : ℂ) ρ) :=
    ((hA.div_const.add (analyticOnNhd_id.mul hA.deriv)).neg).div_const
  have hβ : AnalyticOnNhd ℂ β (ball (0 : ℂ) ρ) := hB.deriv.neg
  refine ⟨ρ, hρ, hρq, C, β, hC, hβ, ?_⟩
  intro z hz
  have he : nativeBorelLocalQ =ᶠ[𝓝 z] pairComplexValue ρ A B := by
    filter_upwards [(Complex.isOpen_slitPlane.inter isOpen_ball).mem_nhds hz] with w hw
    exact heq hw
  have hsq := complexSqrt_sq z
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz.1
  have hs0 : Complex.sqrt z ≠ 0 := by intro hh; rw [hh, zero_pow (by norm_num)] at hsq; exact hz0 hsq.symm
  have hρ0 : (Real.sqrt ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hρ).ne'
  have hactual := nativeBorelLocalQ_hasDerivAt (pair_local_domain_mem_borelSlit (by linarith : ρ ≤ 1) hz)
  have hcand := pairComplexValue_hasDerivAt (ρ := ρ) hz.1 (hA _ hz.2).differentiableAt (hB _ hz.2).differentiableAt
  have hder := hactual.deriv.symm.trans (he.deriv_eq.trans hcand.deriv)
  change slitBorelH (1 - z) = (Complex.sqrt z)⁻¹ * (-(A z / 2 + z * deriv A z) / (Real.sqrt ρ : ℂ)) + (-deriv B z)
  rw [neg_eq_iff_eq_neg.mp hder]
  field_simp
  ring_nf
  rw [hsq]
  ring

end WP.Analysis.PainleveBorel
