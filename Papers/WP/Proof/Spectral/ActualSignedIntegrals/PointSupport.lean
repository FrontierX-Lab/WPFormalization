import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges
import Papers.WP.Proof.Spectral.ModelSpectrum.PartialEigenspaceUniqueness

/-! Nonnegative support of the literal original closed Laplacian point measure. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal
namespace WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.FunnelSmallSpectrumProof

lemma negative_eigenspace_eq_bot {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H→ₗ.[ℂ]H) (hA : ∀u:A.domain,0≤(inner ℂ (u:H) (A u)).re)
    (lam : ℝ) (hlam : lam<0) : PartialSpectral.eigenspace A lam=⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  obtain ⟨huD,hAu⟩:=(mem_eigenspace_iff A lam u).mp hu
  have hpos:=hA ⟨u,huD⟩
  change 0≤(inner ℂ u (A ⟨u,huD⟩)).re at hpos
  rw [hAu,inner_smul_right] at hpos
  have hprod:0≤lam*(inner ℂ u u).re := by
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hpos
  apply (re_inner_self_nonpos (𝕜:=ℂ)).mp
  by_contra hn
  exact (not_lt_of_ge hprod) (mul_neg_of_neg_of_pos hlam (lt_of_not_ge hn))

lemma point_negative_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H→ₗ.[ℂ]H) (hA : ∀u:A.domain,0≤(inner ℂ (u:H) (A u)).re) :
    PartialSpectral.pointSpectralMeasure A (Iio 0)=0 := by
  unfold PartialSpectral.pointSpectralMeasure
  rw [Measure.sum_apply _ measurableSet_Iio]
  apply ENNReal.tsum_eq_zero.mpr
  intro lam
  by_cases hlam:lam<0
  · have hm:PartialSpectral.multiplicity A lam=0 := by
      unfold PartialSpectral.multiplicity
      rw [negative_eigenspace_eq_bot A hA lam hlam,extendedDimension_bot]
    simp [hm]
  · simp [Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Iio,hlam]

/-- Zero and embedded nonnegative modes are retained. No lower/upper count
or eigenvalue enumeration is assumed. Nonnegativity is the old exact BMS leaf. -/
theorem actual_point_negative_zero
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) :
    PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG) (Iio 0)=0 :=
  point_negative_zero _ (ActualOperator.laplacian_nonnegative Γ hG)

end WP.V5.Stage1.RegularizedHeat.SignedIntegrals
