import Papers.WP.Proof.Spectral.RawLowSpace.ConstantSpan

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.RawLowSpace
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.CriticalMatching
open WP.V5.Spectral.FunnelSmallSpectrumProof WP.V5.Spectral.OriginalRayleigh
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- An actual domain representative of the LITERAL constant. -/
def literalConstantDomain : (ActualOperator.laplacian Γ hG).domain :=
  ⟨ActualOperator.oneL2 Γ,((mem_eigenspace_iff _ _ _).mp (source_oneL2_mem_eigenspace_zero Γ hG)).choose⟩

def normalizedLiteralConstant : (ActualOperator.laplacian Γ hG).domain :=
  ((‖ActualOperator.oneL2 Γ‖:ℂ)⁻¹) • literalConstantDomain Γ hG

lemma normalizedLiteralConstant_value :
    (normalizedLiteralConstant Γ hG:ActualPDE.L2Space Γ)=
      ((‖ActualOperator.oneL2 Γ‖:ℂ)⁻¹) • ActualOperator.oneL2 Γ := rfl

lemma normalizedLiteralConstant_norm : ‖(normalizedLiteralConstant Γ hG:ActualPDE.L2Space Γ)‖=1 := by
  rw [normalizedLiteralConstant_value]
  simp only [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (source_oneL2_ne_zero Γ))

lemma normalizedLiteralConstant_eigen :
    (ActualOperator.laplacian Γ hG) (normalizedLiteralConstant Γ hG)=0 := by
  have he:=((mem_eigenspace_iff _ _ _).mp (source_oneL2_mem_eigenspace_zero Γ hG)).choose_spec
  simp only [Complex.ofReal_zero,zero_smul] at he
  change (ActualOperator.laplacian Γ hG).toFun
    (((‖ActualOperator.oneL2 Γ‖:ℂ)⁻¹) • literalConstantDomain Γ hG)=0
  rw [map_smul]
  change ((‖ActualOperator.oneL2 Γ‖:ℂ)⁻¹) •
    ((ActualOperator.laplacian Γ hG) ⟨ActualOperator.oneL2 Γ,_⟩)=0
  rw [he,smul_zero]

/-- The value graph is preserved: its span is the original constants,
not the span of an arbitrarily chosen zero-eigenspace vector. -/
lemma normalizedLiteralConstant_span :
    Submodule.span ℂ {(normalizedLiteralConstant Γ hG:ActualPDE.L2Space Γ)}=ActualOperator.constants Γ := by
  rw [normalizedLiteralConstant_value]
  exact Submodule.span_singleton_smul_eq
    (isUnit_iff_ne_zero.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr (source_oneL2_ne_zero Γ))))) _

lemma normalizedLiteralConstant_orthogonal (t:ℝ) (u:ActualPDE.L2Space Γ)
    (hu:u∈actualWindowSpace Γ hG t) :
    inner ℂ (normalizedLiteralConstant Γ hG:ActualPDE.L2Space Γ) u=0 := by
  apply (Submodule.isOrtho_iff_inner_eq.mp (literal_constants_orthogonal_window Γ hG t)) _ _ u hu
  rw [←normalizedLiteralConstant_span Γ hG]
  exact Submodule.subset_span (Set.mem_singleton _)
end WP.V5.Spectral.RawLowSpace
