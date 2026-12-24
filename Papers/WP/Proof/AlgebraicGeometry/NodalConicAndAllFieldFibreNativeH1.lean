import Papers.WP.Proof.AlgebraicGeometry.ThreeOpenStructureSheafH1Lifting

/-! Native degree-one structure-sheaf cohomology of the original conic and ALL
original field-point fibres, using their original structural coefficient actions. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Polynomial
namespace WP.AlgebraicGeometry.NodalH1
open WP.Geometry AffineH1 ProjectiveH1
variable (K : Type u) [Field K]

/-- The original ground action is fixed before its vanishing is proved. -/
def conicH1 : ModuleCat.{u} K := structureH1 (ProjectiveNode.conic K)
  (GroundSections.constants (ProjectiveNode.structureMorphism K)).hom

theorem conicH1_smul (a : K) (x : conicH1 K) :
    a • x = letI := structureHasExt (ProjectiveNode.conic K)
      Sheaf.H.map (coefficientAction (structureModuleSheaf (ProjectiveNode.conic K)
        (GroundSections.constants (ProjectiveNode.structureMorphism K)).hom) a) 1 x := rfl

/-- Actual Ext-defined H1, killed by a genuine global lift in its canonical
injective presentation. No Cech-to-derived or normalization hypothesis is an input. -/
theorem conic_native_H1_subsingleton :
    letI := structureHasExt (ProjectiveNode.conic K)
    Subsingleton ((structureAb (ProjectiveNode.conic K)).H 1) := by
  let := structureHasExt (ProjectiveNode.conic K)
  let F := structureAb (ProjectiveNode.conic K)
  let i : F ⟶ Injective.under F := Injective.ι F
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
  exact subsingleton_H1_of_global_surjective S hS
    (conic_global_surjective K i (cokernel.π i) (cokernel.condition i) hS)

instance conicH1_subsingleton : Subsingleton (conicH1 K) := conic_native_H1_subsingleton K

theorem conicH1_finite : Module.Finite K (conicH1 K) where
  fg_top := ⟨∅, by
    ext x
    simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot,
      Submodule.mem_top, iff_true]
    exact Subsingleton.elim x 0⟩

theorem conicH1_finrank : Module.finrank K (conicH1 K) = 0 :=
  Module.finrank_zero_of_subsingleton

variable (L : Type u) [Field L] (ρ : Polynomial K →+* L)

/-- The same zero-fibre iso transports actual lifting, not an assumed H1 iso.
The original total/L/K triangles of this very iso remain those already proved. -/
theorem zero_field_fibre_global_surjective
    (h0 : GeneralFieldFibre.scalarValue K L ρ = 0)
    {I Q : AdditiveSheaves (GeneralFieldFibre.Fibre K L ρ)}
    (i : structureAb (GeneralFieldFibre.Fibre K L ρ) ⟶ I) (p : I ⟶ Q)
    (w : i ≫ p = 0) (hS : (ShortComplex.mk i p w).ShortExact) :
    Function.Surjective (p.hom.app (op ⊤)) :=
  global_surjective_of_structure_iso (GeneralFibreGlobal.zeroFibreIso K L ρ h0).symm
    (conic_global_surjective L) i p w hS

theorem zero_field_fibre_native_H1_subsingleton
    (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    letI := structureHasExt (GeneralFieldFibre.Fibre K L ρ)
    Subsingleton ((structureAb (GeneralFieldFibre.Fibre K L ρ)).H 1) := by
  let := structureHasExt (GeneralFieldFibre.Fibre K L ρ)
  let F := structureAb (GeneralFieldFibre.Fibre K L ρ)
  let i : F ⟶ Injective.under F := Injective.ι F
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
  exact subsingleton_H1_of_global_surjective S hS
    (zero_field_fibre_global_surjective K L ρ h0 i (cokernel.π i) (cokernel.condition i) hS)

/-- ALL ordinary field-point maps, with no surjectivity or nonzero-scalar input. -/
theorem all_field_fibre_native_H1_subsingleton :
    letI := structureHasExt (GeneralFieldFibre.Fibre K L ρ)
    Subsingleton ((structureAb (GeneralFieldFibre.Fibre K L ρ)).H 1) := by
  by_cases h0 : GeneralFieldFibre.scalarValue K L ρ = 0
  · exact zero_field_fibre_native_H1_subsingleton K L ρ h0
  · exact nonzero_field_fibre_native_H1_subsingleton K L ρ h0

/-- This is the SAME module defined before the vanishing proof in the parent:
its action is the original L-ground action, not a new action on the zero group. -/
theorem all_fieldFibreH1_subsingleton : Subsingleton (fieldFibreH1 K L ρ) :=
  all_field_fibre_native_H1_subsingleton K L ρ

theorem all_fieldFibreH1_finite : Module.Finite L (fieldFibreH1 K L ρ) := by
  let := all_fieldFibreH1_subsingleton K L ρ
  exact { fg_top := ⟨∅, by
    ext x
    simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot,
      Submodule.mem_top, iff_true]
    exact Subsingleton.elim x 0⟩ }

theorem all_fieldFibreH1_finrank : Module.finrank L (fieldFibreH1 K L ρ) = 0 := by
  let := all_fieldFibreH1_subsingleton K L ρ
  exact Module.finrank_zero_of_subsingleton

end WP.AlgebraicGeometry.NodalH1
