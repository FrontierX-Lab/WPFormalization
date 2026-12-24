import Papers.WP.Proof.AlgebraicGeometry.ActualGradedProjEventuallyFlat
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGeneratedKernel
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGeneratedDensity

/-! Flatness for the actual scheme-theoretic image of the original section comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] {X : Scheme.{0}} {ι : Type}
    (q : X ⟶ Spec (CommRingCat.of R)) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev G := actualAffineSectionRing_grade q O u

/-- When the original high power section modules are flat, the literal
coefficient morphism of the original section Proj is flat. -/
theorem actualAffineSectionProj_flat_of_eventuallyFlat (N : ℕ)
    (h : ∀ d, N ≤ d → Module.Flat R (actualAffinePowerSections q O u d)) :
    Flat (gradedProjToCoefficients (G q O u)) := by
  apply gradedProjToCoefficients_flat_of_eventuallyFlat _ N
  intro d hd
  let _ : Module.Flat R (actualAffinePowerSections q O u d) := h d hd
  let i := actualAffineSectionRing_gradeInclusion q O u d
  have hi : Function.Injective i :=
    DirectSum.of_injective (β := actualZariskiLinePowerSections O u) d
  have he : G q O u d = LinearMap.range i := actualAffineSectionRing_grade_eq_range q O u d
  let j := i.codRestrict (G q O u d) (fun x => by
    rw [he]
    exact ⟨x, rfl⟩)
  let E : actualAffinePowerSections q O u d ≃ₗ[R] G q O u d :=
    LinearEquiv.ofBijective j ⟨fun x y hxy => hi (congrArg Subtype.val hxy), fun z => by
      have hz : z.val ∈ LinearMap.range i := he ▸ z.property
      obtain ⟨x, hx⟩ := hz
      exact ⟨x, Subtype.ext hx⟩⟩
  exact Module.Flat.of_linearEquiv E.symm

variable [Finite ι]

set_option maxHeartbeats 2800000 in
-- The original schematic image immersion is an isomorphism over the actual affine base.
/-- The full original comparison has a flat schematic image if its
original sufficiently high section modules are flat. This includes nonreduced bases. -/
theorem actualAffineSectionProj_generatedImage_flat_of_eventuallyFlat [IsProper q]
    (hu : ∀ i j, IsUnit (u i j)) (hO : ∀ i, IsAffineOpen ((⊤ : X.Opens) ⊓ O i))
    (hOverlap : ∀ i j, IsAffineOpen ((⊤ : X.Opens) ⊓ (O i ⊓ O j)))
    (hCover : actualZariskiLineSectionProj_generatedOpen O u = ⊤) (N : ℕ)
    (hFlat : ∀ d, N ≤ d → Module.Flat R (actualAffinePowerSections q O u d)) :
    Flat ((actualAffineSectionProj_generatedMap O u q hu).imageι ≫
      gradedProjToCoefficients (G q O u)) := by
  let a := actualAffineSectionProj_generatedMap O u q hu
  let e := actualAffineSectionRing_groundProjIso q O u
  let _ : IsProper a := (actualAffineSectionProj_generatedMap_proper_surjective O u hO hOverlap
    hu q hCover).1
  let f := actualZariskiLineSectionProj_generatedMap O u hu
  have hf : f = a ≫ e.hom := by
    change f = (f ≫ e.inv) ≫ e.hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let _ : QuasiCompact f := hf.symm ▸ (inferInstance : QuasiCompact (a ≫ e.hom))
  let _ : IsIso a.imageι := actualAffineSectionProj_generatedImage_isIso O u hu hO hOverlap q
  let _ : Flat (gradedProjToCoefficients (G q O u)) :=
    actualAffineSectionProj_flat_of_eventuallyFlat q O u N hFlat
  exact inferInstanceAs (Flat (a.imageι ≫ gradedProjToCoefficients (G q O u)))

end WP.AlgebraicGeometry
