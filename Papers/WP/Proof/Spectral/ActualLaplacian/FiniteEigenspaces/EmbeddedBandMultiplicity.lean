import Papers.WP.Proof.Spectral.ActualLaplacian.FiniteEigenspaces.BoundedEmbeddedBand
import Papers.WP.Proof.Spectral.OperatorFormCore.RealEigenspan

/-! Full multiplicity in bounded actual embedded spectral bands. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open PartialSpectral WP.V5.Spectral.OperatorFormCore WP.V5.Stage1.CriticalMatching
open WP.V5.Spectral.FunnelSmallSpectrumProof

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG : GraphSingleValued (closedDifferentialGraph Γ))

local notation "A" => laplacian Γ hG

/-- Every actual embedded eigenvalue in the closed band. -/
def embeddedBandEnergies (R : ℝ) : Set ℝ :=
  {β | β ∈ Icc (1/4 : ℝ) R ∧ IsEigenvalue A β}

/-- The whole actual eigenspan on the original operator domain. -/
def embeddedBandSpace (R : ℝ) : Submodule ℂ (A).domain :=
  realEigenspan A (embeddedBandEnergies Γ hG R)

variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

omit [IsFiniteMeasure (ActualPDE.surfaceArea Γ)] in
private theorem embeddedBandSpace_map_eq_finset_sup (R : ℝ)
    (hB : (embeddedBandEnergies Γ hG R).Finite) :
    (embeddedBandSpace Γ hG R).map (A).domain.subtype =
      hB.toFinset.sup (fun β => eigenspace A β) := by
  classical
  rw [embeddedBandSpace,realEigenspan,Submodule.map_iSup]
  apply le_antisymm
  · apply iSup_le
    intro β
    exact Finset.le_sup (f := fun β => eigenspace A β) (hB.mem_toFinset.mpr β.property)
  · apply Finset.sup_le
    intro β hβ
    exact le_iSup (fun b : embeddedBandEnergies Γ hG R => eigenspace A b.val)
      ⟨β,hB.mem_toFinset.mp hβ⟩

/-- The actual spectral span has finite dimension in every bounded
embedded energy window. -/
theorem finiteDimensional_embeddedBandSpace (R : ℝ) (hR : 1/4 ≤ R) :
    FiniteDimensional ℂ (embeddedBandSpace Γ hG R) := by
  let W := embeddedBandSpace Γ hG R
  have hB : (embeddedBandEnergies Γ hG R).Finite :=
    finite_actual_embedded_eigenvalues_bounded Γ hG R hR
  let : ∀ β : ℝ, FiniteDimensional ℂ (eigenspace A β) :=
    fun β => finite_dimensional_actual_eigenspace Γ hG β
  let : FiniteDimensional ℂ (W.map (A).domain.subtype) := by
    rw [embeddedBandSpace_map_eq_finset_sup Γ hG R hB]
    infer_instance
  let E := Submodule.equivMapOfInjective (A).domain.subtype (A).domain.subtype_injective W
  exact FiniteDimensional.of_injective E.toLinearMap E.injective

/-- The original mass of a bounded embedded band equals the complex
dimension of the whole original eigenspan on that band. -/
theorem actual_embedded_point_measure_eq_finrank (R : ℝ) (hR : 1/4 ≤ R) :
    pointSpectralMeasure A (Icc (1/4 : ℝ) R) =
      (Module.finrank ℂ (embeddedBandSpace Γ hG R) : ℝ≥0∞) := by
  classical
  have hB : (embeddedBandEnergies Γ hG R).Finite :=
    finite_actual_embedded_eigenvalues_bounded Γ hG R hR
  let s := hB.toFinset
  let : ∀ β : ℝ, FiniteDimensional ℂ (eigenspace A β) :=
    fun β => finite_dimensional_actual_eigenspace Γ hG β
  have hOut (β : ℝ) (hβ : β ∉ s) :
      (PartialSpectral.multiplicity A β • Measure.dirac β) (Icc (1/4 : ℝ) R) = 0 := by
    by_cases hI : β ∈ Icc (1/4 : ℝ) R
    · have hZero : eigenspace A β = ⊥ := by
        by_contra hNe
        exact hβ (hB.mem_toFinset.mpr ⟨hI,hNe⟩)
      rw [PartialSpectral.multiplicity,hZero,extendedDimension_bot,zero_smul]
      rfl
    · rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ measurableSet_Icc,
        indicator_of_notMem hI,mul_zero]
  have hSum : pointSpectralMeasure A (Icc (1/4 : ℝ) R) =
      ∑ β ∈ s, (Module.finrank ℂ (eigenspace A β) : ℝ≥0∞) := by
    rw [pointSpectralMeasure,Measure.sum_apply _ measurableSet_Icc,tsum_eq_sum hOut]
    apply Finset.sum_congr rfl
    intro β hβ
    have hI : β ∈ Icc (1/4 : ℝ) R := (hB.mem_toFinset.mp hβ).1
    rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem hI,mul_one,
      PartialSpectral.multiplicity,extendedDimension_eq_finrank]
  have hAdj : LinearPMap.IsFormalAdjoint A A := by
    have hSA := laplacian_selfAdjoint Γ hG
    have h := LinearPMap.adjoint_isFormalAdjoint hSA.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp hSA] at h
  have hOrth : Pairwise fun β γ : ℝ => Submodule.IsOrtho (eigenspace A β) (eigenspace A γ) :=
    fun β γ h => partial_eigenspaces_orthogonal A hAdj β γ h
  have hDim := (Submodule.equivMapOfInjective (A).domain.subtype (A).domain.subtype_injective
    (embeddedBandSpace Γ hG R)).finrank_eq
  rw [embeddedBandSpace_map_eq_finset_sup Γ hG R hB,
    finrank_finset_sup_of_pairwise_orthogonal _ _ hOrth] at hDim
  rw [hSum,hDim,Nat.cast_sum]

end WP.V5.Task2.CriticalMoving.ActualOperator
