import Papers.WP.Proof.Spectral.CriticalMatching.Complement.ReducingResolvent
import Papers.WP.Proof.Spectral.CriticalMatching.Projection.ProjectionResidual

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.CriticalComplement
open Set MeasureTheory
open WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.CriticalMatching WP.V5.Stage1.CriticalProjection
open WP.V5.Spectral.FunnelSmallSpectrumProof
open scoped UpperHalfPlane MatrixGroups
variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) (t : ℝ)
variable [FiniteDimensional ℂ (actualWindowSpace Γ hG t)]

theorem actual_complement_projection_domain (v : (ActualOperator.laplacian Γ hG).domain) :
    (actualWindowSpace Γ hG t)ᗮ.starProjection v ∈ (ActualOperator.laplacian Γ hG).domain := by
  rw [←projection_complement_eq Γ hG t]
  exact projection_complement_in_operator_domain Γ hG t v

theorem actual_complement_projection_commutes (v : (ActualOperator.laplacian Γ hG).domain) :
    ActualOperator.laplacian Γ hG
      ⟨(actualWindowSpace Γ hG t)ᗮ.starProjection v,actual_complement_projection_domain Γ hG t v⟩ =
        (actualWindowSpace Γ hG t)ᗮ.starProjection (ActualOperator.laplacian Γ hG v) := by
  have he := actual_projection_residual_identity Γ hG t 0 v
  simp only [Complex.ofReal_zero,zero_smul,sub_zero] at he
  have hq : (actualWindowSpace Γ hG t)ᗮ.starProjection (v : ActualPDE.L2Space Γ) =
      (v : ActualPDE.L2Space Γ)-actualWindowProjection Γ hG t v := by
    rw [←projection_complement_eq Γ hG t]
    rfl
  calc
    _ = ActualOperator.laplacian Γ hG
        ⟨(v : ActualPDE.L2Space Γ)-actualWindowProjection Γ hG t v,
          projection_complement_in_operator_domain Γ hG t v⟩ :=
      congrArg (ActualOperator.laplacian Γ hG) (Subtype.ext hq)
    _ = _ := he
    _ = _ := congrArg (fun Q : ActualPDE.L2Space Γ →L[ℂ] ActualPDE.L2Space Γ =>
      Q (ActualOperator.laplacian Γ hG v)) (projection_complement_eq Γ hG t)

/-- The genuine complement part is self-adjoint; this is proved from the
already established actual domain preservation and commutation, not assumed. -/
theorem actual_complement_selfAdjoint :
    IsSelfAdjoint (part (ActualOperator.laplacian Γ hG) (actualWindowSpace Γ hG t)ᗮ) :=
  reducing_part_selfAdjoint _ _ (actual_complement_projection_domain Γ hG t)
    (actual_complement_projection_commutes Γ hG t) (ActualOperator.laplacian_selfAdjoint Γ hG)

theorem actual_complement_realSpectrum_subset :
    realSpectrum (part (ActualOperator.laplacian Γ hG) (actualWindowSpace Γ hG t)ᗮ) ⊆
      realSpectrum (ActualOperator.laplacian Γ hG) :=
  reducing_realSpectrum_subset _ _ (actual_complement_projection_domain Γ hG t)
    (actual_complement_projection_commutes Γ hG t)

omit [FiniteDimensional ℂ (actualWindowSpace Γ hG t)] in
/-- The ENTIRE multiplicity at every positive energy <=t is removed from the
part. This is point-spectrum exclusion, not yet full-spectrum exclusion. -/
theorem actual_complement_low_eigenspace_zero (lam : ℝ) (hl : 0 < lam)
    (hlt : lam ≤ t) (hlq : lam < 1/4) :
    eigenspace (part (ActualOperator.laplacian Γ hG) (actualWindowSpace Γ hG t)ᗮ) lam = ⊥ := by
  apply bot_unique
  intro u hu
  obtain ⟨hud,hBu⟩ := (mem_eigenspace_iff _ lam u).mp hu
  have he := part_apply_coe (ActualOperator.laplacian Γ hG) (actualWindowSpace Γ hG t)ᗮ ⟨u,hud⟩
  have hAu : (u : ActualPDE.L2Space Γ) ∈ eigenspace (ActualOperator.laplacian Γ hG) lam := by
    apply (mem_eigenspace_iff _ lam _).mpr
    refine ⟨part_domain_mem_ambient _ _ ⟨u,hud⟩,?_⟩
    rw [←he,hBu]
    rfl
  have huE : (u : ActualPDE.L2Space Γ) ∈ actualWindowSpace Γ hG t :=
    eigenspace_le_actualWindowSpace Γ hG t ⟨lam,hl.le,hlq⟩ hl hlt hAu
  have hz : (u : ActualPDE.L2Space Γ) = 0 :=
    inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp u.property u huE)
  exact (Submodule.mem_bot ℂ).mpr (Subtype.ext hz)

omit [FiniteDimensional ℂ (actualWindowSpace Γ hG t)] in
theorem actual_complement_low_not_eigenvalue (lam : ℝ) (hl : 0 < lam)
    (hlt : lam ≤ t) (hlq : lam < 1/4) :
    ¬IsEigenvalue (part (ActualOperator.laplacian Γ hG) (actualWindowSpace Γ hG t)ᗮ) lam := by
  unfold IsEigenvalue
  rw [actual_complement_low_eigenspace_zero Γ hG t lam hl hlt hlq]
  exact not_ne_iff.mpr rfl

end WP.V5.Stage1.CriticalComplement
