import Papers.WP.Proof.Spectral.Huang.Skeleton.Complete.ActualSeparatingSectors
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace WP.V5.Spectral.LiteralCompleteProof
open WP WP.External Finset Real RawFollowup

lemma separating_boundary_finite_sum (P : PsiTheory) (G : WeilPeterssonGeometry P)
    {g n : ℕ} (S : Finset (SeparatingAllocation g n)) (x : ℝ) (hx : 0 ≤ x) :
    (∑q∈S,separatingWeight G q x) ≤ exp x*(∑q∈S,separatingWeight G q 0) := by
  rw [mul_sum]
  apply sum_le_sum
  intro q _
  simpa only [mul_comm] using CoefficientIdentification.actual_separating_weight_boundary_upper G q x hx

/-- Complete actual appended paragraph, before coupling its constants to the
numbered carrier clauses. All sharper inputs are produced internally. -/
theorem appended_separating_exists (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ B κ : ℝ, 2 ≤ B ∧ 0 < κ ∧ AppendedSeparating P G B κ := by
  classical
  obtain ⟨B,κ,hB,hκ,hdata⟩ := sharp_separating_data_exists P G
  refine ⟨B,κ,hB,hκ,?_⟩
  intro g n r J hr hd Θ hΘ hΘinv
  have hg := source_separating_genus g n r J hr hd
  obtain ⟨hpoint,hfixed⟩ := hdata g (by omega) n Θ hΘ hΘinv
  obtain ⟨hnear,hdeep⟩ := actual_separating_sectors_from_sharp P G B κ hB hdata g hg n r J hr hd Θ hΘ hΘinv
  have hbin := LiteralSkeletonProof.exact_deep_binomial_chain g n 0 (r-1) J
    (separatingSourceDomain_to_raw g n r J hr hd)
  refine ⟨hpoint,hfixed,?_,hnear,hdeep,hbin.1,hbin.2,
    RawUpper.raw_separating_log_cost g n r hg hr,?_⟩
  · intro d hdr hdJ
    exact LiteralSeparatingProof.source_separating_plain_ratio g n r J d hd hdr hdJ
  · intro x hx
    refine ⟨?_,?_,?_,?_⟩
    · intro q
      calc
        _ ≤ separatingWeight G q 0*exp x :=
          CoefficientIdentification.actual_separating_weight_boundary_upper G q x hx
        _ ≤ _ := mul_le_mul_of_nonneg_right (hpoint q) (exp_pos x).le
        _ = _ := mul_comm _ _
    · intro d hd1
      exact (separating_boundary_finite_sum P G
        ((univ:Finset (SeparatingAllocation g n)).filter (fun q=>separatingDeficit q=d)) x hx).trans
        (mul_le_mul_of_nonneg_left (hfixed d hd1) (exp_pos x).le)
    · have hb : (∑q:SeparatingAllocation g n,
          if r ≤ separatingDeficit q ∧ separatingDeficit q ≤ J then separatingWeight G q x else 0) ≤
          exp x*separatingNearTail G g n r J := by
        simpa only [sum_filter,separatingNearTail] using separating_boundary_finite_sum P G
          ((univ:Finset (SeparatingAllocation g n)).filter
            (fun q=>r ≤ separatingDeficit q ∧ separatingDeficit q ≤ J)) x hx
      exact hb.trans (mul_le_mul_of_nonneg_left hnear (exp_pos x).le)
    · have hb : (∑q:SeparatingAllocation g n,
          if r ≤ separatingDeficit q ∧ J<separatingDeficit q then separatingWeight G q x else 0) ≤
          exp x*separatingDeepTail G g n r J := by
        simpa only [sum_filter,separatingDeepTail] using separating_boundary_finite_sum P G
          ((univ:Finset (SeparatingAllocation g n)).filter
            (fun q=>r ≤ separatingDeficit q ∧ J<separatingDeficit q)) x hx
      exact hb.trans (mul_le_mul_of_nonneg_left hdeep (exp_pos x).le)

end WP.V5.Spectral.LiteralCompleteProof
