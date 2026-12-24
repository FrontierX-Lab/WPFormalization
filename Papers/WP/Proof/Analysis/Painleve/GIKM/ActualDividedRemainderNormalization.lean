import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedReferenceCauchyLimit
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedCircleEndpoint

/-! The entire original Cauchy remainder has its identity limit on the reference ray. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Set PainleveKapaevActual PainleveSpectralConeActual
open scoped Topology Matrix.Norms.Elementwise

/-- The actual entire reconstruction has the identity value at reference infinity. -/
theorem tendsto_actualDividedCauchyRemainder_referenceRay {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (hx : (-6 * (a : ℂ) ^ 2) ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 (-6 * (a : ℂ) ^ 2) = 1) (i j : Fin 2)
    {F : ℂ → ℂ}
    (hAgree : EqOn F (fun z => actualKapaevDeformedCorrection a ρ (-6 * (a : ℂ) ^ 2) z i j -
      actualDividedCauchySum a ρ (-6 * (a : ℂ) ^ 2) i j z) (actualDividedOffSupport a ρ)) :
    Tendsto (fun t : ℝ => F (spectralConeRay (t ^ 2) (Real.pi / 5))) atTop
      (𝓝 ((1 : Mat2) i j)) := by
  let ψ (t : ℝ) := spectralConeRay (t ^ 2) (Real.pi / 5)
  have hT := tendsto_actualKapaevDeformedCorrection_referenceRay h hx
  have hEntry : Continuous (fun M : Mat2 => M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hEntryT := hEntry.continuousAt.tendsto.comp hT
  have hR : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hC := (tendsto_actualDividedCauchySum_referenceRay h hx hZero i j).comp hR
  have ht := hEntryT.sub hC
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [hR.eventually (eventually_actualDividedReferenceRay_off_support h)] with t ht
  exact (hAgree ht).symm

/-- Boundedness of the actual entire remainder suffices for the exact
original divided Lax reconstruction. -/
theorem eq_actualDividedCorrection_identity_add_Cauchy_of_bounded_remainder {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (hx : (-6 * (a : ℂ) ^ 2) ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 (-6 * (a : ℂ) ^ 2) = 1) (i j : Fin 2)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hB : Bornology.IsBounded (range F))
    (hAgree : EqOn F (fun z => actualKapaevDeformedCorrection a ρ (-6 * (a : ℂ) ^ 2) z i j -
      actualDividedCauchySum a ρ (-6 * (a : ℂ) ^ 2) i j z) (actualDividedOffSupport a ρ)) :
    EqOn (fun z => actualKapaevDeformedCorrection a ρ (-6 * (a : ℂ) ^ 2) z i j)
      (fun z => (1 : Mat2) i j + actualDividedCauchySum a ρ (-6 * (a : ℂ) ^ 2) i j z)
      (actualDividedOffSupport a ρ) := by
  obtain ⟨c, hc⟩ := hF.exists_const_forall_eq_of_bounded hB
  have ht := tendsto_actualDividedCauchyRemainder_referenceRay h hx hZero i j hAgree
  have hconst : Tendsto (fun _ : ℝ => c) atTop (𝓝 ((1 : Mat2) i j)) :=
    ht.congr fun t => hc (spectralConeRay (t ^ 2) (Real.pi / 5))
  have he := tendsto_nhds_unique hconst tendsto_const_nhds
  intro z hz
  exact sub_eq_iff_eq_add.mp ((hAgree hz).symm.trans ((hc z).trans he.symm))

end WP.Analysis.PainleveKapaevSaddleActual
