import Papers.WP.Proof.AlgebraicGeometry.SoberSchemeDimensionCovers
import Papers.WP.Proof.AlgebraicGeometry.NodalConicAndAllFieldFibreNativeH1
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.AlgebraicGeometry.Noetherian

/-! Dimension ONE of the original schemes and actual finite presentation of the family. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
namespace WP.AlgebraicGeometry.CurveGenus
open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
  WP.Geometry.ProjectiveZeroFiber
variable (K : Type u) [Field K]

theorem polynomialScheme_dimension :
    topologicalKrullDim (Spec (CommRingCat.of (Polynomial K))) = 1 := by
  change topologicalKrullDim (PrimeSpectrum (Polynomial K)) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

theorem line_dimension : topologicalKrullDim (projectiveLine K) = 1 := by
  have hcover (x : projectiveLine K) :
      ∃ b y, linePolynomialChart K b y = x := by
    have hx : x ∈ (linePolynomialChart K false).opensRange ⊔
        (linePolynomialChart K true).opensRange := by
      rw [ProjectiveH1.lineChartRanges_cover]; trivial
    rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact ⟨false, y, hy⟩
    · exact ⟨true, y, hy⟩
  have hupper : topologicalKrullDim (projectiveLine K) ≤ 1 :=
    dimension_le_of_open_cover
      (Y := fun _ : Bool => Spec (CommRingCat.of (Polynomial K)))
      (fun b => linePolynomialChart K b) (fun b => (linePolynomialChart K b).isOpenEmbedding)
      hcover 1 (fun _ => (polynomialScheme_dimension K).le)
  have hlower := (linePolynomialChart K false).isOpenEmbedding.isInducing.topologicalKrullDim_le
  rw [polynomialScheme_dimension] at hlower
  exact le_antisymm hupper hlower

theorem conic_dimension : topologicalKrullDim (ProjectiveNode.conic K) = 1 := by
  let (b : Bool) : IsClosedImmersion (componentMorphism K b) :=
    componentMorphism_isClosedImmersion K b
  have hcover (x : ProjectiveNode.conic K) : ∃ b y, componentMorphism K b y = x := by
    have hx : x ∈ Set.range (componentMorphism K false) ∪
        Set.range (componentMorphism K true) := by
      rw [componentMorphism_cover]; trivial
    rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact ⟨false, y, hy⟩
    · exact ⟨true, y, hy⟩
  have hupper : topologicalKrullDim (ProjectiveNode.conic K) ≤ 1 :=
    dimension_le_one_of_closed_cover (Y := fun _ : Bool => projectiveLine K)
      (fun b => componentMorphism K b) (fun b => (componentMorphism K b).isClosedEmbedding)
      hcover (fun _ => (line_dimension K).le)
  have hlower := (ProjectiveZeroFiber.specialInfinityEmbedding K false).isOpenEmbedding
    |>.isInducing.topologicalKrullDim_le
  rw [polynomialScheme_dimension] at hlower
  exact le_antisymm hupper hlower

/-- No new projectivity predicate is inferred from merely naming a Proj quotient.
The already proved proper morphism is LFP over the actual Noetherian base. -/
theorem family_locallyOfFinitePresentation :
    LocallyOfFinitePresentation (ProjectiveSmoothing.structureMorphism K) := by
  let := ProjectiveSmoothing.structureMorphism_proper K
  infer_instance

/-- Mathlib's finite-presentation convention is precisely these three properties. -/
theorem family_finitePresentation_properties :
    LocallyOfFinitePresentation (ProjectiveSmoothing.structureMorphism K) ∧
      QuasiCompact (ProjectiveSmoothing.structureMorphism K) ∧
        QuasiSeparated (ProjectiveSmoothing.structureMorphism K) := by
  let := ProjectiveSmoothing.structureMorphism_proper K
  exact ⟨family_locallyOfFinitePresentation K, inferInstance, inferInstance⟩

variable (L : Type u) [Field L] (ρ : Polynomial K →+* L)

theorem fieldFibre_dimension : topologicalKrullDim (GeneralFieldFibre.Fibre K L ρ) = 1 := by
  by_cases h0 : GeneralFieldFibre.scalarValue K L ρ = 0
  · exact (IsHomeomorph.topologicalKrullDim_eq _
      (GeneralFibreGlobal.zeroFibreIso K L ρ h0).hom.homeomorph.isHomeomorph).trans
      (conic_dimension L)
  · exact (IsHomeomorph.topologicalKrullDim_eq _
      (GeneralFibreGlobal.nonzeroFibreIso K L ρ h0).hom.homeomorph.isHomeomorph).trans
      (line_dimension L)

theorem fieldFibre_proper : IsProper (GeneralFieldFibre.structureMorphism K L ρ) := by
  let := ProjectiveSmoothing.structureMorphism_proper K
  change IsProper (pullback.snd (ProjectiveSmoothing.structureMorphism K)
    (GeneralFieldFibre.fieldPoint K L ρ))
  infer_instance

theorem fieldFibre_locallyOfFinitePresentation :
    LocallyOfFinitePresentation (GeneralFieldFibre.structureMorphism K L ρ) := by
  let := family_locallyOfFinitePresentation K
  change LocallyOfFinitePresentation (pullback.snd (ProjectiveSmoothing.structureMorphism K)
    (GeneralFieldFibre.fieldPoint K L ρ))
  infer_instance

theorem fieldFibre_finitePresentation_properties :
    LocallyOfFinitePresentation (GeneralFieldFibre.structureMorphism K L ρ) ∧
      QuasiCompact (GeneralFieldFibre.structureMorphism K L ρ) ∧
        QuasiSeparated (GeneralFieldFibre.structureMorphism K L ρ) := by
  let := fieldFibre_proper K L ρ
  exact ⟨fieldFibre_locallyOfFinitePresentation K L ρ, inferInstance, inferInstance⟩

end WP.AlgebraicGeometry.CurveGenus
