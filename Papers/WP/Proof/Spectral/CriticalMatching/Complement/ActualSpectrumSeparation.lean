import Papers.WP.Proof.Spectral.CriticalMatching.Complement.ActualComplement

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.CriticalComplement
open Set MeasureTheory
open WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.CriticalMatching WP.V5.Stage1.CriticalProjection
open scoped UpperHalfPlane MatrixGroups
variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) (t : ℝ)
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

omit [IsFiniteMeasure (ActualPDE.surfaceArea Γ)] in
theorem actual_L2_separable : TopologicalSpace.SeparableSpace (ActualPDE.L2Space Γ) := by
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  infer_instance

omit [IsFiniteMeasure (ActualPDE.surfaceArea Γ)] in
theorem actual_complement_space_separable :
    TopologicalSpace.SeparableSpace (actualWindowSpace Γ hG t)ᗮ := by
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  infer_instance

section FiniteWindow
variable [FiniteDimensional ℂ (actualWindowSpace Γ hG t)]

theorem actual_complement_spectrum_nonnegative
    (hnc : ¬IsCompact (univ : Set (ActualPDE.Surface Γ))) :
    realSpectrum (part (ActualOperator.laplacian Γ hG) (actualWindowSpace Γ hG t)ᗮ) ⊆ Ici 0 :=
  (actual_complement_realSpectrum_subset Γ hG t).trans
    (ActualOperator.finite_area_noncompact_spectrum Γ hG hnc).1

/-- Any putative positive-low FULL complement-spectrum point is isolated.
This is not the missing isolated-point-is-an-eigenvalue implication. -/
theorem actual_complement_low_spectral_point_isolated
    (hnc : ¬IsCompact (univ : Set (ActualPDE.Surface Γ)))
    (ht : t < 1/4) (lam : ℝ) (hlt : lam ≤ t)
    (hl : lam ∈ realSpectrum
      (part (ActualOperator.laplacian Γ hG) (actualWindowSpace Γ hG t)ᗮ)) :
    ∃ ε : ℝ, 0 < ε ∧ realSpectrum
      (part (ActualOperator.laplacian Γ hG) (actualWindowSpace Γ hG t)ᗮ) ∩
        Ioo (lam-ε) (lam+ε) = {lam} := by
  have hfull := actual_complement_realSpectrum_subset Γ hG t hl
  have hnotess : lam ∉ essentialRealSpectrum (ActualOperator.laplacian Γ hG) := by
    rw [(ActualOperator.finite_area_noncompact_spectrum Γ hG hnc).2.1]
    exact not_le_of_gt (hlt.trans_lt ht)
  have hiso : IsIsolatedFiniteMultiplicityEigenvalue (ActualOperator.laplacian Γ hG) lam := by
    by_contra h
    exact hnotess ⟨hfull,h⟩
  obtain ⟨_,_,ε,hε,hw⟩ := hiso
  refine ⟨ε,hε,Subset.antisymm ?_ ?_⟩
  · intro x hx
    exact hw.le ⟨actual_complement_realSpectrum_subset Γ hG t hx.1,hx.2⟩
  · intro x hx
    have he : x=lam := mem_singleton_iff.mp hx
    subst x
    exact ⟨hl,by constructor <;> linarith⟩

end FiniteWindow
end WP.V5.Stage1.CriticalComplement
