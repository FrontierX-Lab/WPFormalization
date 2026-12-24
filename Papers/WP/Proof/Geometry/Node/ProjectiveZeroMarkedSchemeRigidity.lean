import Papers.WP.Proof.Geometry.Node.ProjectiveNodeBranchSpecialPointRigidity
import Papers.WP.Proof.Geometry.Node.ProjectiveNodalConicReduced

/-! The original four labelled sections rigidify actual scheme automorphisms
of the original zero conic and the same literal arbitrary-field zero fibre.
These are ordinary scheme automorphisms, not a group-scheme finiteAut theorem. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ZeroMarkedRigidity
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ProjectiveNodeComponents ProjectiveLineSpecialPoints ProjectiveZeroMarkedPoints
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
section Conic
variable (K : Type*) [Field K]

theorem conic_four_marks_rigidity (e : ProjectiveNode.conic K ≅ ProjectiveNode.conic K)
    (hK : e.hom ≫ ProjectiveNode.structureMorphism K = ProjectiveNode.structureMorphism K)
    (h : ∀ i : Fin 4, conicMark K i ≫ e.hom = conicMark K i) : e = Iso.refl _ := by
  have hinf (b : Bool) := h (infinityLabel b)
  have hone (b : Bool) := h (movingLabel b)
  have hc : ProjectiveBranchCover.coverMorphism K ≫ e.hom =
      ProjectiveBranchCover.coverMorphism K ≫ 𝟙 _ := by
    apply coprod.hom_ext
    · rw [← Category.assoc, ProjectiveBranchCover.inl_cover, Category.comp_id, ProjectiveBranchCover.inl_cover]
      exact component_fixed K e hinf hK hone false
    · rw [← Category.assoc, ProjectiveBranchCover.inr_cover, Category.comp_id, ProjectiveBranchCover.inr_cover]
      exact component_fixed K e hinf hK hone true
  let : IsReduced (ProjectiveNode.conic K) := ProjectiveNodalReduced.conic_reduced K
  let : IsProper (ProjectiveNode.structureMorphism K) := ProjectiveNode.structureMorphism_proper K
  let : Surjective (ProjectiveBranchCover.coverMorphism K) :=
    ⟨ProjectiveBranchCover.coverMorphism_surjective K⟩
  apply Iso.ext
  exact ext_of_isDominant_of_isSeparated (ProjectiveNode.structureMorphism K)
    (by change e.hom ≫ _ = 𝟙 _ ≫ _; simpa only [Category.id_comp] using hK)
    (ProjectiveBranchCover.coverMorphism K) hc

theorem complex_conic_four_marks_rigidity
    (e : ProjectiveNode.conic ℂ ≅ ProjectiveNode.conic ℂ)
    (hK : e.hom ≫ ProjectiveNode.structureMorphism ℂ = ProjectiveNode.structureMorphism ℂ)
    (h : ∀ i : Fin 4, conicMark ℂ i ≫ e.hom = conicMark ℂ i) : e = Iso.refl _ :=
  conic_four_marks_rigidity ℂ e hK h
end Conic

universe u
variable (K L : Type u) [Field K] [Field L] (ρ : Polynomial K →+* L)

@[reassoc] theorem zero_mark_coordinate
    (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) (i : Fin 4) :
    conicMark L i ≫ (GeneralFibreGlobal.zeroFibreIso K L ρ h0).inv =
      GeneralMarkedFibre.fieldMark K L ρ i := by
  rw [← GeneralMarkedFibre.fieldMark_zeroFibreIso K L ρ h0 i,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem zero_four_marks_rigidity (h0 : GeneralFieldFibre.scalarValue K L ρ = 0)
    (e : GeneralFieldFibre.Fibre K L ρ ≅ GeneralFieldFibre.Fibre K L ρ)
    (hL : e.hom ≫ GeneralFieldFibre.structureMorphism K L ρ =
      GeneralFieldFibre.structureMorphism K L ρ)
    (h : ∀ i : Fin 4, GeneralMarkedFibre.fieldMark K L ρ i ≫ e.hom =
      GeneralMarkedFibre.fieldMark K L ρ i) : e = Iso.refl _ := by
  let I := GeneralFibreGlobal.zeroFibreIso K L ρ h0
  have hg : I.inv ≫ GeneralFieldFibre.structureMorphism K L ρ = ProjectiveNode.structureMorphism L :=
    GeneralFibreGlobal.zeroFibreIso_inv_ground K L ρ h0
  have hg' : I.hom ≫ ProjectiveNode.structureMorphism L = GeneralFieldFibre.structureMorphism K L ρ := by
    rw [← hg, Iso.hom_inv_id_assoc]
  have he := conic_four_marks_rigidity L (I.symm ≪≫ e ≪≫ I)
    (by
      change (I.inv ≫ e.hom ≫ I.hom) ≫ ProjectiveNode.structureMorphism L = _
      simp only [Category.assoc]
      rw [hg', hL, hg])
    (by
      intro i
      change conicMark L i ≫ I.inv ≫ e.hom ≫ I.hom = _
      rw [← Category.assoc, zero_mark_coordinate, ← Category.assoc, h i,
        ← zero_mark_coordinate K L ρ h0 i]
      simp)
  have hh := congrArg (fun a : ProjectiveNode.conic L ≅ ProjectiveNode.conic L =>
    I.hom ≫ a.hom ≫ I.inv) he
  apply Iso.ext
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Iso.refl_hom, Category.id_comp, Category.comp_id] using hh

/-- A case split consuming the separately proved zero and nonzero scheme theorems. -/
theorem all_field_four_marks_rigidity
    (e : GeneralFieldFibre.Fibre K L ρ ≅ GeneralFieldFibre.Fibre K L ρ)
    (hL : e.hom ≫ GeneralFieldFibre.structureMorphism K L ρ =
      GeneralFieldFibre.structureMorphism K L ρ)
    (h : ∀ i : Fin 4, GeneralMarkedFibre.fieldMark K L ρ i ≫ e.hom =
      GeneralMarkedFibre.fieldMark K L ρ i) : e = Iso.refl _ := by
  by_cases h0 : GeneralFieldFibre.scalarValue K L ρ = 0
  · exact zero_four_marks_rigidity K L ρ h0 e hL h
  · exact MarkedFibreRigidity.nonzero_four_marks_rigidity K L ρ h0 e hL h
end WP.Geometry.ZeroMarkedRigidity
