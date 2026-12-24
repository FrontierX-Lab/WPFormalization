import Papers.WP.Proof.Spectral.Hecke.Group.InvolutionIndexTwo
import Papers.WP.Proof.Spectral.Hecke.Group.HeckeActionIdentities

/-! Exact index of the actual transformation groups, with the ineffective
SL centre removed by the original permutation action. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckeIndexTwoProof
open WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups

lemma twoParabolicGroup_le_heckeGroup (w : ℝ) : twoParabolicGroup w ≤ heckeGroup w := by
  unfold twoParabolicGroup heckeGroup
  apply Subgroup.map_mono
  unfold twoParabolicSLGroup heckeSLGroup
  apply (Subgroup.closure_le _).2
  rintro M (rfl|rfl)
  · exact Subgroup.subset_closure (Or.inl rfl)
  · rw [←inversion_conjugate_A]
    exact Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inr rfl))
        (Subgroup.subset_closure (Or.inl rfl)))
      (Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inr rfl)))

/-- The paper's exact index-two subgroup assertion for the LITERAL actual
Hecke transformations. No geometric uniformization or spectral result is a
premise; freeness/nonmembership was proved on the actual source matrices. -/
theorem actual_hecke_index_two (w : ℝ) (hw : 2 < w) :
    (twoParabolicGroup w).relIndex (heckeGroup w)=2 := by
  let F:=MulAction.toPermHom (SL(2,ℝ)) ℍ
  have hB : F (parabolicB w)=F heckeInversion*F (parabolicA w)*(F heckeInversion)⁻¹ := by
    rw [←map_inv,←map_mul,←map_mul,inversion_conjugate_A]
  have hK : twoParabolicGroup w=
      Subgroup.closure {F (parabolicA w),F heckeInversion*F (parabolicA w)*(F heckeInversion)⁻¹} := by
    unfold twoParabolicGroup twoParabolicSLGroup
    rw [MonoidHom.map_closure,Set.image_pair]
    rw [hB]
  have hH : heckeGroup w=Subgroup.closure {F (parabolicA w),F heckeInversion} := by
    unfold heckeGroup heckeSLGroup
    rw [MonoidHom.map_closure,Set.image_pair]
  have hnot:=inversion_action_not_mem_twoParabolic w hw
  rw [hK] at hnot
  rw [hK,hH]
  exact involution_pair_relIndex_two _ _ inversion_action_square hnot

/-- Torsion-freeness of the SAME original actual transformation subgroup,
transported from the genuinely free SL lift rather than an orbifold preimage. -/
theorem actual_twoParabolic_torsionFree (w : ℝ) (hw : 2 < w) :
    ∀ (g : twoParabolicGroup w) (n : ℕ), 0 < n → g^n=1 → g=1 := by
  let _ := WP.V5.Spectral.FunnelPingPongProof.twoParabolicSLGroup_free w hw
  have htf : ∀ (a : twoParabolicSLGroup w) (n : ℕ), 0 < n → a^n=1 → a=1 := by
    rw [WP.V5.Spectral.FunnelPingPongProof.twoParabolicSLGroup_eq_range]
    exact WP.V5.Spectral.FunnelPingPongProof.sourceSLGroup_torsionFree w hw
  intro g n hn hgn
  obtain ⟨M,hM,hMg⟩:=g.property
  let m : twoParabolicSLGroup w := ⟨M,hM⟩
  have hfixed : m^n • UpperHalfPlane.I=UpperHalfPlane.I := by
    have h:=congrArg (fun a:twoParabolicGroup w=>(a:Equiv.Perm ℍ) UpperHalfPlane.I) hgn
    change (M^n) • UpperHalfPlane.I=UpperHalfPlane.I
    change ((MulAction.toPermHom (SL(2,ℝ)) ℍ) (M^n)) UpperHalfPlane.I=UpperHalfPlane.I
    rw [map_pow,hMg]
    exact h
  have hmPow : m^n=1 := IsCancelSMul.eq_one_of_smul hfixed
  have hm1 : m=1 := htf m n hn hmPow
  have hM1 : M=1 := congrArg Subtype.val hm1
  apply Subtype.ext
  change (g:Equiv.Perm ℍ)=1
  rw [hM1,map_one] at hMg
  exact hMg.symm

end WP.V5.Spectral.HeckeIndexTwoProof
