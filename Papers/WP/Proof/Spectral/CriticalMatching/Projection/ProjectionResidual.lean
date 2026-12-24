import Papers.WP.Proof.Spectral.CriticalMatching.Projection.ActualWindowProjection

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalProjection
open Set MeasureTheory
open WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.CriticalMatching
open WP.V5.Spectral.FunnelSmallSpectrumProof
open scoped UpperHalfPlane MatrixGroups

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) (t : ℝ)

theorem actual_window_le_operator_domain :
    actualWindowSpace Γ hG t ≤ (ActualOperator.laplacian Γ hG).domain := by
  refine iSup_le fun e => ?_
  intro v hv
  exact ((mem_eigenspace_iff (ActualOperator.laplacian Γ hG) e.val.val v).mp hv).choose

theorem actual_window_invariant (v : ActualPDE.L2Space Γ)
    (hv : v ∈ actualWindowSpace Γ hG t) :
    ActualOperator.laplacian Γ hG ⟨v,actual_window_le_operator_domain Γ hG t hv⟩ ∈
      actualWindowSpace Γ hG t := by
  let Z : Submodule ℂ (ActualPDE.L2Space Γ) :=
    ((actualWindowSpace Γ hG t).comap (ActualOperator.laplacian Γ hG).toFun).map
      (ActualOperator.laplacian Γ hG).domain.subtype
  have hZ : actualWindowSpace Γ hG t ≤ Z := by
    refine iSup_le fun e => ?_
    intro x hx
    obtain ⟨hd,hAx⟩ := (mem_eigenspace_iff (ActualOperator.laplacian Γ hG) e.val.val x).mp hx
    apply Submodule.mem_map.mpr
    refine ⟨⟨x,hd⟩,?_,rfl⟩
    change ActualOperator.laplacian Γ hG ⟨x,hd⟩ ∈ actualWindowSpace Γ hG t
    rw [hAx]
    exact (actualWindowSpace Γ hG t).smul_mem _
      (eigenspace_le_actualWindowSpace Γ hG t e.val e.property.1 e.property.2 hx)
  obtain ⟨w,hw,hwe⟩ := Submodule.mem_map.mp (hZ hv)
  have he : w = ⟨v,actual_window_le_operator_domain Γ hG t hv⟩ := Subtype.ext hwe
  change ActualOperator.laplacian Γ hG w ∈ actualWindowSpace Γ hG t at hw
  simpa only [he] using hw

section FiniteWindow
variable [FiniteDimensional ℂ (actualWindowSpace Γ hG t)]

theorem projection_in_operator_domain (v : ActualPDE.L2Space Γ) :
    actualWindowProjection Γ hG t v ∈ (ActualOperator.laplacian Γ hG).domain :=
  actual_window_le_operator_domain Γ hG t (projection_mem_window Γ hG t v)

theorem projection_complement_in_operator_domain (v : (ActualOperator.laplacian Γ hG).domain) :
    (v : ActualPDE.L2Space Γ)-actualWindowProjection Γ hG t v ∈
      (ActualOperator.laplacian Γ hG).domain :=
  (ActualOperator.laplacian Γ hG).domain.sub_mem v.property
    (projection_in_operator_domain Γ hG t v)

/-- Actual domain-preserving commutation, proved from formal self-adjointness
and invariance of the same finite eigenspace span; no PVM is assumed. -/
theorem actual_projection_commutes
    (v : (ActualOperator.laplacian Γ hG).domain) :
    ActualOperator.laplacian Γ hG
      ⟨actualWindowProjection Γ hG t v,projection_in_operator_domain Γ hG t v⟩ =
        actualWindowProjection Γ hG t (ActualOperator.laplacian Γ hG v) := by
  have hself := ActualOperator.laplacian_selfAdjoint Γ hG
  have hformal := (ActualOperator.laplacian Γ hG).adjoint_isFormalAdjoint hself.dense_domain
  rw [LinearPMap.isSelfAdjoint_def] at hself
  rw [hself] at hformal
  apply (Submodule.eq_starProjection_of_mem_orthogonal
    (K := actualWindowSpace Γ hG t)
    (actual_window_invariant Γ hG t _ (projection_mem_window Γ hG t v)) ?_).symm
  intro w hw
  have hwdom := actual_window_le_operator_domain Γ hG t hw
  have h1 := hformal ⟨w,hwdom⟩ v
  have h2 := hformal ⟨w,hwdom⟩
    ⟨actualWindowProjection Γ hG t v,projection_in_operator_domain Γ hG t v⟩
  rw [inner_sub_right,←h1,←h2,←inner_sub_right]
  exact (actualWindowSpace Γ hG t).inner_right_of_mem_orthogonal
    (actual_window_invariant Γ hG t w hw) (projection_complement_mem Γ hG t v)

/-- The zero eigenspace is kept on the complement, rather than incorrectly
included in the positive low window. This covers its full multiplicity. -/
theorem actual_projection_zero_mode (v : ActualPDE.L2Space Γ)
    (hv : v ∈ eigenspace (ActualOperator.laplacian Γ hG) 0) :
    actualWindowProjection Γ hG t v = 0 := by
  have hself := ActualOperator.laplacian_selfAdjoint Γ hG
  have hformal := (ActualOperator.laplacian Γ hG).adjoint_isFormalAdjoint hself.dense_domain
  rw [LinearPMap.isSelfAdjoint_def] at hself
  rw [hself] at hformal
  have ho : Submodule.IsOrtho (actualWindowSpace Γ hG t)
      (eigenspace (ActualOperator.laplacian Γ hG) 0) := by
    rw [actualWindowSpace,Submodule.isOrtho_iSup_left]
    intro e
    exact partial_eigenspaces_orthogonal _ hformal e.val.val 0 (ne_of_gt e.property.1)
  exact (actualWindowSpace Γ hG t).starProjection_apply_eq_zero_iff.mpr (ho.ge hv)

theorem actual_projection_residual_identity (β : ℝ)
    (v : (ActualOperator.laplacian Γ hG).domain) :
    ActualOperator.laplacian Γ hG
      ⟨(v : ActualPDE.L2Space Γ)-actualWindowProjection Γ hG t v,
        projection_complement_in_operator_domain Γ hG t v⟩ -
      (β : ℂ) • ((v : ActualPDE.L2Space Γ)-actualWindowProjection Γ hG t v) =
    (ContinuousLinearMap.id ℂ (ActualPDE.L2Space Γ)-actualWindowProjection Γ hG t)
      (ActualOperator.laplacian Γ hG v-(β : ℂ) • (v : ActualPDE.L2Space Γ)) := by
  have he : (⟨(v : ActualPDE.L2Space Γ)-actualWindowProjection Γ hG t v,
      projection_complement_in_operator_domain Γ hG t v⟩ :
      (ActualOperator.laplacian Γ hG).domain) =
      v-⟨actualWindowProjection Γ hG t v,projection_in_operator_domain Γ hG t v⟩ :=
    Subtype.ext rfl
  have hsub : ActualOperator.laplacian Γ hG
      (v-⟨actualWindowProjection Γ hG t v,projection_in_operator_domain Γ hG t v⟩) =
      ActualOperator.laplacian Γ hG v - ActualOperator.laplacian Γ hG
        ⟨actualWindowProjection Γ hG t v,projection_in_operator_domain Γ hG t v⟩ :=
    (ActualOperator.laplacian Γ hG).toFun.map_sub _ _
  rw [he,hsub,actual_projection_commutes Γ hG t v]
  simp only [sub_apply,ContinuousLinearMap.id_apply,map_sub,map_smul,smul_sub]

/-- Real P consumes actual operator residuals contractively. The remaining
state-error coercivity factor 1/b is NOT assumed or asserted here. -/
theorem actual_projection_residual_norm_le (β : ℝ)
    (v : (ActualOperator.laplacian Γ hG).domain) :
    ‖ActualOperator.laplacian Γ hG
      ⟨(v : ActualPDE.L2Space Γ)-actualWindowProjection Γ hG t v,
        projection_complement_in_operator_domain Γ hG t v⟩ -
      (β : ℂ) • ((v : ActualPDE.L2Space Γ)-actualWindowProjection Γ hG t v)‖ ≤
      ‖ActualOperator.laplacian Γ hG v-(β : ℂ) • (v : ActualPDE.L2Space Γ)‖ := by
  rw [actual_projection_residual_identity Γ hG t β v]
  calc
    _ ≤ ‖ContinuousLinearMap.id ℂ (ActualPDE.L2Space Γ)-actualWindowProjection Γ hG t‖ *
        ‖ActualOperator.laplacian Γ hG v-(β : ℂ) • (v : ActualPDE.L2Space Γ)‖ :=
      (ContinuousLinearMap.id ℂ (ActualPDE.L2Space Γ)-actualWindowProjection Γ hG t).le_opNorm _
    _ ≤ 1 * ‖ActualOperator.laplacian Γ hG v-(β : ℂ) • (v : ActualPDE.L2Space Γ)‖ :=
      mul_le_mul_of_nonneg_right (projection_complement_norm_le_one Γ hG t) (norm_nonneg _)
    _ = _ := one_mul _

/-- The actual complement vector is in the domain of the literal restricted
operator. This is a proved bridge, not a reducing-space assumption. -/
theorem actual_complement_part_domain (v : (ActualOperator.laplacian Γ hG).domain) :
    (⟨(v : ActualPDE.L2Space Γ)-actualWindowProjection Γ hG t v,
      projection_complement_mem Γ hG t v⟩ : (actualWindowSpace Γ hG t)ᗮ) ∈
        (part (ActualOperator.laplacian Γ hG) (actualWindowSpace Γ hG t)ᗮ).domain := by
  let q : (ActualOperator.laplacian Γ hG).domain :=
    ⟨(v : ActualPDE.L2Space Γ)-actualWindowProjection Γ hG t v,
      projection_complement_in_operator_domain Γ hG t v⟩
  have hq : ActualOperator.laplacian Γ hG q ∈ (actualWindowSpace Γ hG t)ᗮ := by
    have he := actual_projection_residual_identity Γ hG t 0 v
    simp only [Complex.ofReal_zero,zero_smul,sub_zero] at he
    change ActualOperator.laplacian Γ hG q = _ at he
    rw [he]
    exact projection_complement_mem Γ hG t (ActualOperator.laplacian Γ hG v)
  change _ ∈ (partGraph (ActualOperator.laplacian Γ hG)
    (actualWindowSpace Γ hG t)ᗮ).map (LinearMap.fst ℂ _ _)
  apply Submodule.mem_map.mpr
  refine ⟨(⟨q,projection_complement_mem Γ hG t v⟩,⟨ActualOperator.laplacian Γ hG q,hq⟩),?_,rfl⟩
  change ((q : ActualPDE.L2Space Γ),ActualOperator.laplacian Γ hG q) ∈
    (ActualOperator.laplacian Γ hG).graph
  exact (ActualOperator.laplacian Γ hG).mem_graph q

/-- Any certificate of this genuine part-domain membership gives the SAME
actual Laplacian value, without a chosen proof entering the public TYPE. -/
theorem actual_complement_part_value (v : (ActualOperator.laplacian Γ hG).domain)
    (hv : (⟨(v : ActualPDE.L2Space Γ)-actualWindowProjection Γ hG t v,
      projection_complement_mem Γ hG t v⟩ : (actualWindowSpace Γ hG t)ᗮ) ∈
        (part (ActualOperator.laplacian Γ hG) (actualWindowSpace Γ hG t)ᗮ).domain) :
    ((part (ActualOperator.laplacian Γ hG) (actualWindowSpace Γ hG t)ᗮ)
      ⟨⟨(v : ActualPDE.L2Space Γ)-actualWindowProjection Γ hG t v,
        projection_complement_mem Γ hG t v⟩,hv⟩ : ActualPDE.L2Space Γ) =
      ActualOperator.laplacian Γ hG
        ⟨(v : ActualPDE.L2Space Γ)-actualWindowProjection Γ hG t v,
          projection_complement_in_operator_domain Γ hG t v⟩ := by
  have hh := (part (ActualOperator.laplacian Γ hG) (actualWindowSpace Γ hG t)ᗮ).mem_graph
    ⟨⟨(v : ActualPDE.L2Space Γ)-actualWindowProjection Γ hG t v,
      projection_complement_mem Γ hG t v⟩,hv⟩
  change _ ∈ (operatorFromGraph
    (partGraph (ActualOperator.laplacian Γ hG) (actualWindowSpace Γ hG t)ᗮ)
    (partGraph_singleValued _ _)).graph at hh
  rw [operatorFromGraph_graph] at hh
  exact (ActualOperator.laplacian Γ hG).mem_graph_snd_inj hh
    ((ActualOperator.laplacian Γ hG).mem_graph
      ⟨(v : ActualPDE.L2Space Γ)-actualWindowProjection Γ hG t v,
        projection_complement_in_operator_domain Γ hG t v⟩) rfl

end FiniteWindow
end WP.V5.Stage1.CriticalProjection
