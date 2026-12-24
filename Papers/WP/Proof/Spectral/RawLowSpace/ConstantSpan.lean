import Papers.WP.Proof.Spectral.RawLowSpace.PositiveSpan
import Papers.WP.Proof.Spectral.OriginalRayleigh.Constant

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.RawLowSpace
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.CriticalMatching
open WP.V5.Spectral.ActualLowFamily WP.V5.Spectral.ActualConjugation WP.V5.Spectral.OriginalRayleigh
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- Exactly the full positive prefix plus the LITERAL constant oneL2;
no arbitrary zero-eigenspace vector or whole zero classification. -/
def windowPlusConstant (t:ℝ) : Submodule ℂ (ActualPDE.L2Space Γ) :=
  actualWindowSpace Γ hG t ⊔ ActualOperator.constants Γ

instance windowPlusConstant_finite (t:ℝ) : FiniteDimensional ℂ (windowPlusConstant Γ hG t) := by
  let : FiniteDimensional ℂ (actualWindowSpace Γ hG t):=actualWindowSpace_finite Γ hG t
  unfold windowPlusConstant ActualOperator.constants
  infer_instance

lemma literal_constants_orthogonal_window (t:ℝ) :
    Submodule.IsOrtho (ActualOperator.constants Γ) (actualWindowSpace Γ hG t) := by
  change Submodule.IsOrtho (ActualOperator.constants Γ)
    (⨆e:{e:ActualOperator.LowEnergy //0<e.val ∧ e.val ≤ t},
      PartialSpectral.eigenspace (ActualOperator.laplacian Γ hG) e.val.val)
  rw [Submodule.isOrtho_iSup_right]
  intro e
  have hOne:ActualOperator.constants Γ≤PartialSpectral.eigenspace (ActualOperator.laplacian Γ hG) 0:=by
    apply Submodule.span_le.mpr
    intro v hv
    rcases Set.mem_singleton_iff.mp hv with rfl
    exact source_oneL2_mem_eigenspace_zero Γ hG
  exact Submodule.IsOrtho.mono_left hOne
    (partial_eigenspaces_orthogonal _ (source_formal_adjoint Γ hG) 0 e.val.val (ne_of_lt e.property.1))

/-- The constant contributes exactly ONE to the original full count. -/
theorem windowPlusConstant_finrank (t:ℝ) :
    Module.finrank ℂ (windowPlusConstant Γ hG t)=Module.finrank ℂ (actualWindowSpace Γ hG t)+1 := by
  let : FiniteDimensional ℂ (actualWindowSpace Γ hG t):=actualWindowSpace_finite Γ hG t
  let : FiniteDimensional ℂ (ActualOperator.constants Γ):=by unfold ActualOperator.constants;infer_instance
  have hdim:=Submodule.finrank_sup_add_finrank_inf_eq (actualWindowSpace Γ hG t) (ActualOperator.constants Γ)
  rw [(literal_constants_orthogonal_window Γ hG t).symm.disjoint.eq_bot,finrank_bot,add_zero] at hdim
  unfold windowPlusConstant
  rw [hdim]
  exact congrArg (fun m=>Module.finrank ℂ (actualWindowSpace Γ hG t)+m)
    (finrank_span_singleton (source_oneL2_ne_zero Γ))

lemma literal_oneL2_conjugate : actualConjugate Γ (ActualOperator.oneL2 Γ)=ActualOperator.oneL2 Γ := by
  have hc:=actualConjugate_toLp Γ (fun _=>1) (memLp_const (1:ℂ))
  simpa only [ActualOperator.oneL2,star_one] using hc

lemma literal_constants_conjugate (u:ActualPDE.L2Space Γ) (hu:u∈ActualOperator.constants Γ) :
    actualConjugate Γ u∈ActualOperator.constants Γ := by
  obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hu
  rw [actualConjugate_complex_smul,literal_oneL2_conjugate]
  exact Submodule.smul_mem _ (star c) (Submodule.subset_span (Set.mem_singleton _))

/-- Stability is proved for this actual whole subspace, including its
literal constant. It is not inferred from the ANY-zero-mode existential. -/
theorem windowPlusConstant_conjugate (t:ℝ) (u:ActualPDE.L2Space Γ)
    (hu:u∈windowPlusConstant Γ hG t) : actualConjugate Γ u∈windowPlusConstant Γ hG t := by
  obtain ⟨v,hv,w,hw,rfl⟩:=Submodule.mem_sup.mp hu
  rw [map_add]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (original_window_conjugate Γ hG t v hv))
    (Submodule.mem_sup_right (literal_constants_conjugate Γ w hw))
end WP.V5.Spectral.RawLowSpace
