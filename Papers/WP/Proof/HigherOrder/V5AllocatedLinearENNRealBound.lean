import Papers.WP.Proof.HigherOrder.V5AllocatedLinearPointBound

noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

lemma ofReal_raw_path_norm_product (P : PsiTheory) (σ0 σ1 : ℝ)
    (hσ0 : 0 < σ0) (hσ01 : σ0 < σ1) (hσρ : σ1 < Real.log kernelReferenceRadius)
    (M : ℕ) (hM : 2 ≤ M) (k : ℕ) (role : LinearAllocation) (U : ℝ) (hU : 0 ≤ U) :
    ENNReal.ofReal (U*(rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M k .profile).toReal*
      realScalarSupProduct (fun j row => (rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M j row).toReal) role) =
      ENNReal.ofReal U*rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M k .profile*
        scalarSupProduct (rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M) role := by
  rw [ENNReal.ofReal_mul (mul_nonneg hU ENNReal.toReal_nonneg),ENNReal.ofReal_mul hU,
    ENNReal.ofReal_toReal (raw_path_sup_ne_top P σ0 σ1 hσ0 hσ01 hσρ M hM k .profile),
    ofReal_scalar_sup_product P σ0 σ1 hσ0 hσ01 hσρ M hM role]

lemma allocated_linear_ennreal_pointwise (P : PsiTheory) (σ0 σ1 : ℝ)
    (hσ0 : 0 < σ0) (hσ01 : σ0 < σ1) (hσρ : σ1 < Real.log kernelReferenceRadius) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      let ns := rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M
      ∀ j k q : ℕ, ∀ role : LinearAllocation, 1 ≤ j → scalarOrder role+k+q = j-1 →
      ∀ a ∈ Ioc (0:ℝ) (σ1-σ0), ∀ d : List ℕ, 1 ≤ d.length →
      ∀ pivot : ℕ, pivot < d.length → ∀ z ∈ kernelReferenceDomain,
      let Z := pathWeight M d.length j a
      ENNReal.ofReal ‖allocatedLinearTerm P z d pivot k q role‖ ≤
        ENNReal.ofReal (C*(2*(d.sum:ℝ)+d.length+1)*Z^k*Real.exp (a/(M:ℝ))*Z^(scalarOrder role)*
          ((a/(M:ℝ))^q*Z^q/(q.factorial:ℝ))*Real.exp ((σ0+a*(k:ℝ)/j)*d.sum))*
          ns k .profile*scalarSupProduct ns role := by
  obtain ⟨C,hC,hpoint⟩ := allocated_linear_real_pointwise P σ0 σ1 hσ0 hσ01 hσρ
  refine ⟨C,hC,?_⟩
  intro M hM
  dsimp only
  intro j k q role hj horder a ha d hd pivot hpivot z hz
  have hap : 0 < a := ha.1
  have hZ : 0 ≤ pathWeight M d.length j a := by unfold pathWeight;positivity
  have hb := ENNReal.ofReal_le_ofReal (hpoint M hM j k q role hj horder a ha d hd pivot hpivot z hz)
  rw [ofReal_raw_path_norm_product P σ0 σ1 hσ0 hσ01 hσρ M hM k role _ (by positivity)] at hb
  exact hb

end WP.HigherOrder.V5
