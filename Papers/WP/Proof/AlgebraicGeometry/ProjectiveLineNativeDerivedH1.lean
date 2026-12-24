import Papers.WP.Proof.AlgebraicGeometry.ProjectiveLineLaurentSectionSplitting
import Papers.WP.Proof.Geometry.Node.FieldFibreGlobalSections

/-! Native derived H1 of the same P1 and the same nonzero literal field fibres. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace WP.AlgebraicGeometry.ProjectiveH1
open AffineH1 WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine

variable (K : Type u) [Field K]

theorem lineChartRanges_cover :
    (linePolynomialChart K false).opensRange ⊔ (linePolynomialChart K true).opensRange = ⊤ := by
  have h := (lineTwoChartCover K).iSup_opensRange
  change (⨆ b : Bool, (linePolynomialChart K b).opensRange) = ⊤ at h
  simpa only [iSup_bool_eq, sup_comm] using h

/-- The actual P1 lifting property, with its difference hypothesis completely discharged. -/
theorem line_global_surjective {I Q : AdditiveSheaves (projectiveLine K)}
    (i : structureAb (projectiveLine K) ⟶ I) (p : I ⟶ Q) (w : i ≫ p = 0)
    (hS : (ShortComplex.mk i p w).ShortExact) :
    Function.Surjective (p.hom.app (op ⊤)) :=
  global_surjective_of_two_affine_charts (fun _ => CommRingCat.of (Polynomial K))
    (linePolynomialChart K) (lineChartRanges_cover K) (line_section_difference K) i p w hS

/-- The original structure sheaf's actual Ext-defined H1 is zero. -/
theorem line_native_H1_subsingleton :
    letI := structureHasExt (projectiveLine K)
    Subsingleton ((structureAb (projectiveLine K)).H 1) := by
  let := structureHasExt (projectiveLine K)
  let F := structureAb (projectiveLine K)
  let i : F ⟶ Injective.under F := Injective.ι F
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
  exact subsingleton_H1_of_global_surjective S hS
    (line_global_surjective K i (cokernel.π i) (cokernel.condition i) hS)

/-- Transport actual lifts across the ordinary original scheme isomorphism. -/
theorem global_surjective_of_structure_iso {X Y : Scheme.{u}} (e : X ≅ Y)
    (hX : ∀ {I Q : AdditiveSheaves X} (i : structureAb X ⟶ I) (p : I ⟶ Q)
      (w : i ≫ p = 0), (ShortComplex.mk i p w).ShortExact →
        Function.Surjective (p.hom.app (op ⊤)))
    {I Q : AdditiveSheaves Y} (i : structureAb Y ⟶ I) (p : I ⟶ Q)
    (w : i ≫ p = 0) (hS : (ShortComplex.mk i p w).ShortExact) :
    Function.Surjective (p.hom.app (op ⊤)) := by
  let G := openRestriction e.hom
  let S := ShortComplex.mk i p w
  let E := openRestriction_structureIso e.hom
  let i' := E.inv ≫ G.map i
  let p' := G.map p
  have w' : i' ≫ p' = 0 := by
    simp only [i', p', Category.assoc, ← Functor.map_comp, w, Functor.map_zero, comp_zero]
  let T := ShortComplex.mk i' p' w'
  let EI : T ≅ S.map G := ShortComplex.isoMk E.symm (Iso.refl _) (Iso.refl _)
    (by simp only [T, S, i', ShortComplex.map_f,
      Iso.symm_hom, Iso.refl_hom, Category.comp_id])
    (by simp only [T, S, p', ShortComplex.map_g,
      Iso.refl_hom, Category.id_comp, Category.comp_id])
  have hT := ShortComplex.shortExact_of_iso EI.symm (openRestriction_shortExact e.hom S hS)
  have hh := hX i' p' w' hT
  change Function.Surjective (p.hom.app (op (e.hom ''ᵁ ⊤))) at hh
  have ht : e.hom ''ᵁ ⊤ = ⊤ :=
    e.hom.image_top_eq_opensRange.trans (Scheme.Hom.opensRange_of_isIso e.hom)
  rw [ht] at hh
  exact hh

/-- This is the original ground-constant action, fixed before the vanishing proof. -/
def lineH1 : ModuleCat.{u} K := structureH1 (projectiveLine K)
  (WP.Geometry.GroundSections.constants (lineStructureMorphism K)).hom

theorem lineH1_smul (a : K) (x : lineH1 K) :
    a • x = letI := structureHasExt (projectiveLine K)
      Sheaf.H.map (coefficientAction (structureModuleSheaf (projectiveLine K)
        (WP.Geometry.GroundSections.constants (lineStructureMorphism K)).hom) a) 1 x := rfl

instance lineH1_subsingleton : Subsingleton (lineH1 K) := line_native_H1_subsingleton K

theorem lineH1_finite : Module.Finite K (lineH1 K) where
  fg_top := ⟨∅, by
    ext x
    simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot,
      Submodule.mem_top, iff_true]
    exact Subsingleton.elim x 0⟩

theorem lineH1_finrank : Module.finrank K (lineH1 K) = 0 := Module.finrank_zero_of_subsingleton

variable (L : Type u) [Field L] (ρ : Polynomial K →+* L)

/-- Arbitrary field-point map, not assumed surjective; the original literal fibre. -/
theorem nonzero_field_fibre_native_H1_subsingleton
    (hc : WP.Geometry.GeneralFieldFibre.scalarValue K L ρ ≠ 0) :
    letI := structureHasExt (WP.Geometry.GeneralFieldFibre.Fibre K L ρ)
    Subsingleton ((structureAb (WP.Geometry.GeneralFieldFibre.Fibre K L ρ)).H 1) := by
  let := structureHasExt (WP.Geometry.GeneralFieldFibre.Fibre K L ρ)
  let F := structureAb (WP.Geometry.GeneralFieldFibre.Fibre K L ρ)
  let i : F ⟶ Injective.under F := Injective.ι F
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
  apply subsingleton_H1_of_global_surjective S hS
  exact global_surjective_of_structure_iso
    (WP.Geometry.GeneralFibreGlobal.nonzeroFibreIso K L ρ hc).symm
    (line_global_surjective L) i (cokernel.π i) (cokernel.condition i) hS

/-- The native H1 module uses the SAME original L-ground constants as original H0. -/
def fieldFibreH1 : ModuleCat.{u} L :=
  structureH1 (WP.Geometry.GeneralFieldFibre.Fibre K L ρ)
    (WP.Geometry.GroundSections.constants
      (WP.Geometry.GeneralFieldFibre.structureMorphism K L ρ)).hom

theorem fieldFibreH1_smul (a : L) (x : fieldFibreH1 K L ρ) :
    a • x = letI := structureHasExt (WP.Geometry.GeneralFieldFibre.Fibre K L ρ)
      Sheaf.H.map (coefficientAction
        (structureModuleSheaf (WP.Geometry.GeneralFieldFibre.Fibre K L ρ)
          (WP.Geometry.GroundSections.constants
            (WP.Geometry.GeneralFieldFibre.structureMorphism K L ρ)).hom) a) 1 x := rfl

theorem fieldFibreH1_subsingleton
    (hc : WP.Geometry.GeneralFieldFibre.scalarValue K L ρ ≠ 0) :
    Subsingleton (fieldFibreH1 K L ρ) :=
 
  nonzero_field_fibre_native_H1_subsingleton K L ρ hc

theorem fieldFibreH1_finite
    (hc : WP.Geometry.GeneralFieldFibre.scalarValue K L ρ ≠ 0) :
    Module.Finite L (fieldFibreH1 K L ρ) :=
  by
  have := fieldFibreH1_subsingleton K L ρ hc
  exact { fg_top := ⟨∅, by
    ext x
    simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot,
      Submodule.mem_top, iff_true]
    exact Subsingleton.elim x 0⟩ }

theorem fieldFibreH1_finrank
    (hc : WP.Geometry.GeneralFieldFibre.scalarValue K L ρ ≠ 0) :
    Module.finrank L (fieldFibreH1 K L ρ) = 0 :=
  by
  have := fieldFibreH1_subsingleton K L ρ hc
  exact Module.finrank_zero_of_subsingleton

end WP.AlgebraicGeometry.ProjectiveH1
