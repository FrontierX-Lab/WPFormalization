import Papers.WP.Proof.HigherOrder.V5AllocatedArbitraryPathSum

noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

def realScalarSupProduct (ns : ℕ → FourRow → ℝ) : LinearAllocation → ℝ
  | .merger i => ns i .cusp
  | .nonseparating i1 i2 => ns i1 .cusp*max (ns i2 .genus) (ns i2 .descent)

lemma realScalarSupProduct_nonneg (ns : ℕ → FourRow → ℝ) (hns : ∀ j row, 0 ≤ ns j row)
    (role : LinearAllocation) : 0 ≤ realScalarSupProduct ns role := by
  cases role with
  | merger i => exact hns i .cusp
  | nonseparating i1 i2 => exact mul_nonneg (hns i1 .cusp) (le_max_of_le_left (hns i2 .genus))

lemma allocated_linear_real_pointwise (P : PsiTheory) (σ0 σ1 : ℝ)
    (hσ0 : 0 < σ0) (hσ01 : σ0 < σ1) (hσρ : σ1 < Real.log kernelReferenceRadius) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      let ns := fun j row => (rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M j row).toReal
      ∀ j k q : ℕ, ∀ role : LinearAllocation, 1 ≤ j → scalarOrder role+k+q = j-1 →
      ∀ a ∈ Ioc (0:ℝ) (σ1-σ0), ∀ d : List ℕ, 1 ≤ d.length →
      ∀ pivot : ℕ, pivot < d.length → ∀ z ∈ kernelReferenceDomain,
      let Z := pathWeight M d.length j a
      ‖allocatedLinearTerm P z d pivot k q role‖ ≤
        C*(2*(d.sum:ℝ)+d.length+1)*Z^k*Real.exp (a/(M:ℝ))*Z^(scalarOrder role)*
          ((a/(M:ℝ))^q*Z^q/(q.factorial:ℝ))*Real.exp ((σ0+a*(k:ℝ)/j)*d.sum)*
          ns k .profile*realScalarSupProduct ns role := by
  obtain ⟨Cm,hCm,hm⟩ := allocated_merger_real_bound P σ0 σ1 hσ0 hσ01 hσρ
  obtain ⟨Cn,hCn,hn⟩ := allocated_nonseparating_real_bound P σ0 σ1 hσ0 hσ01 hσρ
  refine ⟨max Cm Cn,hCm.trans_le (le_max_left _ _),?_⟩
  intro M hM
  dsimp only
  intro j k q role hj horder a ha d hd pivot hpivot z hz
  have hap : 0 < a := ha.1
  have hZ : 0 ≤ pathWeight M d.length j a := by unfold pathWeight;positivity
  cases role with
  | merger i =>
    have hb := hm M hM j i k q hj (by simpa only [scalarOrder] using horder) a ha d hd pivot hpivot z hz
    dsimp only [scalarOrder,realScalarSupProduct]
    apply hb.trans
    gcongr
    exact le_max_left _ _
  | nonseparating i1 i2 =>
    have hb := hn M hM j i1 i2 k q hj (by simpa only [scalarOrder] using horder) a ha d hd pivot hpivot z hz
    dsimp only [scalarOrder,realScalarSupProduct]
    calc
      _ ≤ Cn*(2*(d.sum:ℝ)+d.length+1)*pathWeight M d.length j a^k*Real.exp (a/(M:ℝ))*
        pathWeight M d.length j a^(i1+i2)*((a/(M:ℝ))^q*pathWeight M d.length j a^q/(q.factorial:ℝ))*
        Real.exp ((σ0+a*(k:ℝ)/j)*d.sum)*
        (rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M k .profile).toReal*
        ((rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M i1 .cusp).toReal*
          max (rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M i2 .genus).toReal
            (rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M i2 .descent).toReal) := by
          simpa only [mul_assoc] using hb
      _ ≤ _ := by gcongr;exact le_max_right _ _

lemma ofReal_scalar_sup_product (P : PsiTheory) (σ0 σ1 : ℝ)
    (hσ0 : 0 < σ0) (hσ01 : σ0 < σ1) (hσρ : σ1 < Real.log kernelReferenceRadius)
    (M : ℕ) (hM : 2 ≤ M) (role : LinearAllocation) :
    ENNReal.ofReal (realScalarSupProduct
      (fun j row => (rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M j row).toReal) role) =
      scalarSupProduct (rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M) role := by
  cases role with
  | merger i =>
    exact ENNReal.ofReal_toReal (raw_path_sup_ne_top P σ0 σ1 hσ0 hσ01 hσρ M hM i .cusp)
  | nonseparating i1 i2 =>
    dsimp only [realScalarSupProduct,scalarSupProduct]
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_max,
      ENNReal.ofReal_toReal (raw_path_sup_ne_top P σ0 σ1 hσ0 hσ01 hσρ M hM i1 .cusp),
      ENNReal.ofReal_toReal (raw_path_sup_ne_top P σ0 σ1 hσ0 hσ01 hσρ M hM i2 .genus),
      ENNReal.ofReal_toReal (raw_path_sup_ne_top P σ0 σ1 hσ0 hσ01 hσρ M hM i2 .descent)]

end WP.HigherOrder.V5
