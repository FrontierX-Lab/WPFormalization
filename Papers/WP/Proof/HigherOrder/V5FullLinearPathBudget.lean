import Papers.WP.Proof.HigherOrder.V5PathNormalization

noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

lemma allocated_path_norm_nonneg (P : PsiTheory) (z : ℂ) (v : ℕ → List ℕ) (dir : ℕ → ℕ)
    (n k q : ℕ) (role : LinearAllocation) : 0 ≤ allocatedPathNorm P z v dir n k q role := by
  unfold allocatedPathNorm
  positivity

lemma full_linear_path_triangle (P : PsiTheory) (z : ℂ) (v : ℕ → List ℕ) (dir : ℕ → ℕ)
    (n j : ℕ) : fullLinearPathNorm P z v dir n j ≤
      ∑ i ∈ Finset.range j, ∑ k ∈ Finset.range j, ∑ q ∈ Finset.range j,
        if i+k+q=j-1 then allocatedPathNorm P z v dir n k q (.merger i)+
          ∑ i1 ∈ Finset.range (i+1), allocatedPathNorm P z v dir n k q (.nonseparating i1 (i-i1)) else 0 := by
  unfold fullLinearPathNorm fullLinearCoefficient
  calc
    _ ≤ ∑ s ∈ Finset.range n, ∑ i ∈ Finset.range j, ∑ k ∈ Finset.range j, ∑ q ∈ Finset.range j,
        if i+k+q=j-1 then ‖allocatedLinearTerm P z (v s) (dir s) k q (.merger i)‖+
          ∑ i1 ∈ Finset.range (i+1), ‖allocatedLinearTerm P z (v s) (dir s) k q (.nonseparating i1 (i-i1))‖ else 0 := by
      apply Finset.sum_le_sum
      intro s hs
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i hi
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k hk
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro q hq
      split_ifs
      · exact (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      · simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q hq
      split_ifs with he
      · simp only [Finset.sum_add_distrib,allocatedPathNorm]
        congr 1
        rw [Finset.sum_comm]
      · simp

lemma normalized_full_linear_path_bound (P : PsiTheory) (σ0 σ1 : ℝ)
    (hσ0 : 0 < σ0) (hσ01 : σ0 < σ1) (hσρ : σ1 < Real.log kernelReferenceRadius) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      let ns := rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M
      ∀ j : ℕ, 1 ≤ j → ∀ a ∈ Ioc (0:ℝ) (σ1-σ0),
      ∀ d : List ℕ, 1 ≤ d.length → ∀ v dir n, IsDegreePath v dir n d → ∀ z ∈ kernelReferenceDomain,
      ENNReal.ofReal (fullLinearPathNorm P z v dir n j/
        (pathWeight M d.length j a^j*Real.exp ((σ0+a)*d.sum))) ≤
        ENNReal.ofReal (C*Real.exp (a/(M:ℝ)))*fullLinearBudget ns M j a := by
  obtain ⟨C,hC,hpart⟩ := normalized_allocated_path_bound P σ0 σ1 hσ0 hσ01 hσρ
  refine ⟨C,hC,?_⟩
  intro M hM
  dsimp only
  intro j hj a ha d hd v dir n hv z hz
  let ns := rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M
  let den := pathWeight M d.length j a^j*Real.exp ((σ0+a)*d.sum)
  have hap : 0 < a := ha.1
  have hden : 0 < den := by dsimp [den,pathWeight];positivity
  have hnonneg : ∀ k q role, 0 ≤ allocatedPathNorm P z v dir n k q role :=
    allocated_path_norm_nonneg P z v dir n
  have hNN : ∀ i k q, 0 ≤ (if i+k+q=j-1 then
      allocatedPathNorm P z v dir n k q (.merger i)+
        ∑ i1 ∈ Finset.range (i+1), allocatedPathNorm P z v dir n k q (.nonseparating i1 (i-i1)) else 0)/den := by
    intro i k q
    apply div_nonneg _ hden.le
    split_ifs
    · exact add_nonneg (hnonneg _ _ _) (Finset.sum_nonneg (fun _ _ => hnonneg _ _ _))
    · rfl
  have hsum : ENNReal.ofReal (fullLinearPathNorm P z v dir n j/den) ≤
      ∑ i ∈ Finset.range j, ∑ k ∈ Finset.range j, ∑ q ∈ Finset.range j,
        if i+k+q=j-1 then ENNReal.ofReal (allocatedPathNorm P z v dir n k q (.merger i)/den)+
          ∑ i1 ∈ Finset.range (i+1), ENNReal.ofReal (allocatedPathNorm P z v dir n k q (.nonseparating i1 (i-i1))/den) else 0 := by
    apply (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (full_linear_path_triangle P z v dir n j) hden.le)).trans_eq
    simp_rw [Finset.sum_div]
    rw [ENNReal.ofReal_sum_of_nonneg (by intro i hi;exact Finset.sum_nonneg (fun k hk => Finset.sum_nonneg (fun q hq => hNN i k q)))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [ENNReal.ofReal_sum_of_nonneg (by intro k hk;exact Finset.sum_nonneg (fun q hq => hNN i k q))]
    apply Finset.sum_congr rfl
    intro k hk
    rw [ENNReal.ofReal_sum_of_nonneg (by intro q hq;exact hNN i k q)]
    apply Finset.sum_congr rfl
    intro q hq
    split_ifs
    · rw [add_div,Finset.sum_div,ENNReal.ofReal_add (div_nonneg (hnonneg _ _ _) hden.le) (Finset.sum_nonneg (fun _ _ => div_nonneg (hnonneg _ _ _) hden.le)),
        ENNReal.ofReal_sum_of_nonneg (by intro i1 hi1;exact div_nonneg (hnonneg _ _ _) hden.le)]
    · simp
  apply hsum.trans
  unfold fullLinearBudget
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  split_ifs with he
  · have hm := hpart M hM j k q (.merger i) hj (by simpa [scalarOrder] using he) a ha d hd v dir n hv z hz
    have hns : ∀ i1 ∈ Finset.range (i+1),
        ENNReal.ofReal (allocatedPathNorm P z v dir n k q (.nonseparating i1 (i-i1))/den) ≤
          ENNReal.ofReal (C*Real.exp (a/(M:ℝ)))*ns k .profile*
            scalarSupProduct ns (.nonseparating i1 (i-i1))*ENNReal.ofReal ((a/(M:ℝ))^q/(q.factorial:ℝ)) := by
      intro i1 hi1
      apply hpart M hM j k q (.nonseparating i1 (i-i1)) hj _ a ha d hd v dir n hv z hz
      dsimp [scalarOrder]
      have hi1' := Finset.mem_range.mp hi1
      omega
    apply (add_le_add hm (Finset.sum_le_sum hns)).trans_eq
    dsimp only [ns,scalarSupProduct,fullScalarBudget]
    simp only [mul_add,add_mul,Finset.mul_sum,Finset.sum_mul]
    congr 1
    · ac_rfl
    · apply Finset.sum_congr rfl
      intro i1 hi1
      ac_rfl
  · simp

end WP.HigherOrder.V5
