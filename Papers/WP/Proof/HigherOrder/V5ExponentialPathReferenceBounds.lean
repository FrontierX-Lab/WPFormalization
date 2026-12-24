import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining2.PathSumDefinitions
import Papers.WP.Proof.HigherOrder.V5CanonicalCoefficientBounds
import Papers.WP.Proof.HigherOrder.V5PolynomialCertificate.KernelMoments

noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

lemma reference_exponential_coefficient_bounds (P : PsiTheory) (σ : ℝ)
    (hσ : 0 < σ) (hσρ : σ < Real.log kernelReferenceRadius) :
    ∃ C B m : ℝ, 0 < C ∧ 0 < B ∧ 0 < m ∧
      (∀ j : ℕ, ∀ d : List ℕ, ∀ z ∈ kernelReferenceDomain,
        ‖ComplexCanonical.profileCoefficient P kernelReferenceRoot z d j‖ ≤
          C*B^j*(d.length+m*j)^j*Real.exp (σ*d.sum)) ∧
      (∀ j p : ℕ, 1 ≤ p → ∀ z ∈ kernelReferenceDomain,
        ‖ComplexCanonical.cuspCoefficient P kernelReferenceRoot z p j‖+
          ‖ComplexCanonical.genusCoefficient P kernelReferenceRoot z p j‖ ≤
          C*B^j*(p+m*j)^j) := by
  obtain ⟨K,A₀,_hΩ,_hΩv,_hcover,hρ,hK,hA₀,_hR,_hunit,_hraw,
    _hR0,_hR',_hA,hAb,_hcoef,hbound,_hcrit,_hmom,_hsmallA,hsmallB,_hphysical⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      ComplexCanonical.common_complex_canonical_inputs))
  obtain ⟨T,hT,hsmall⟩ := hsmallB P
  exact canonical_coefficients_gevrey_one_on kernelReferenceDomain P kernelReferenceRoot
    kernelReferenceRadius K A₀ T σ hρ hK hA₀ hT hσ hσρ
    (fun z hz l => (hbound z hz l).2.1) (fun z hz l => (hbound z hz l).2.2)
    (fun z hz => (hAb z hz).2) hsmall

lemma exponential_path_scale_comparison (gap m a : ℝ) (M p j : ℕ)
    (_hgap : 0 < gap) (hm : 0 < m) (hM : 2 ≤ M) (ha : a ∈ Ioc (0:ℝ) gap) :
    (p:ℝ)+m*j ≤ max 1 (m*gap/2)*pathWeight M p j a := by
  let D : ℝ := max 1 (m*gap/2)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hDm : m*gap/2 ≤ D := le_max_right _ _
  have hMR : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hp : (0:ℝ) ≤ p := Nat.cast_nonneg _
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have hmD : m*a ≤ D*(M:ℝ) := by
    have ha' := mul_le_mul_of_nonneg_left ha.2 hm.le
    have hD0 : 0 ≤ D := by linarith
    have he := mul_le_mul_of_nonneg_left hMR hD0
    nlinarith
  have hjD : m*(j:ℝ) ≤ D*((M:ℝ)*j/a) := by
    rw [←mul_div_assoc]
    apply (le_div_iff₀ ha.1).mpr
    convert mul_le_mul_of_nonneg_right hmD hj using 1 <;> ring
  dsimp only [pathWeight]
  change (p:ℝ)+m*j ≤ D*((p:ℝ)+(M:ℝ)*j/a)
  nlinarith [mul_le_mul_of_nonneg_right hD1 hp]

end WP.HigherOrder.V5
