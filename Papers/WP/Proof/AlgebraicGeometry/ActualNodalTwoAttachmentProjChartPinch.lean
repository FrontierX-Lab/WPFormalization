import Papers.WP.Proof.AlgebraicGeometry.ActualNodalTwoAttachmentSectionPinch
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGeneratedKernel

/-! The literal standard affine chart of the contracted section Proj is the
actual two-point pinching of the original retained normalization sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
    [IsReduced X] [IsNoetherian X] [LocallyOfFiniteType q]
    {ι : Type} [Finite ι] (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
    {n : ℕ} (s : actualZariskiLinePowerSections O u n)

private abbrev U := actualZariskiLinePowerSections_nonvanishing O u s
private abbrev elem := actualZariskiLineSectionRing_gradeInclusion O u n s
private abbrev G := actualZariskiLineSectionRing_grade O u
private abbrev ν := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev i := actualNodalSingularι q
private abbrev a := pullback.fst (ν (X := X)) (i q)
private abbrev b := pullback.snd (ν (X := X)) (i q)
private abbrev normalized : CommRingCat := Γ(_, (ν (X := X)) ⁻¹ᵁ U O u s)
private abbrev singular : CommRingCat := Γ(_, (i q) ⁻¹ᵁ U O u s)
private abbrev branches : CommRingCat := Γ(_, (a q ≫ ν (X := X)) ⁻¹ᵁ U O u s)
private abbrev restrictBranch :=
  (a q).appLE ((ν (X := X)) ⁻¹ᵁ U O u s) ((a q ≫ ν (X := X)) ⁻¹ᵁ U O u s) le_rfl
private abbrev restrictOrigin := (b q).appLE ((i q) ⁻¹ᵁ U O u s)
  ((a q ≫ ν (X := X)) ⁻¹ᵁ U O u s) (by rw [pullback.condition]; exact le_rfl)

variable {B : Type} [CommRing B] [Algebra K B] (f g : B →ₐ[K] K)
    (N : normalized O u s ≃+* K × B) (D : singular q O u s ≃+* K × K)
    (E : branches q O u s ≃+* (K × K) × (K × K))
    (hN : ∀ r, E (restrictBranch q O u s r) =
      (((N r).1, f (N r).2), ((N r).1, g (N r).2)))
    (hD : ∀ r, E (restrictOrigin q O u s r) = (((D r).1, (D r).1), ((D r).2, (D r).2)))

set_option maxRecDepth 4200 in
set_option maxHeartbeats 3000000 in
-- Compose the genuine section localization with the two original conductor restrictions.
/-- The original standard chart on the contracted target is the spectrum of the actual pinching
ring once the original four node residues have the two matching restriction readouts. -/
def actualNodalTwoAttachmentProjChartPinch
    (h : AtWorstNodal q) (hn : 0 < n)
    (hAff : ∀ i, IsAffineOpen ((⊤ : X.Opens) ⊓ O i))
    (hOverlap : ∀ i j, IsAffineOpen ((⊤ : X.Opens) ⊓ (O i ⊓ O j)))
    (hu : ∀ i j, IsUnit (u i j)) :
    (Proj.basicOpen (G O u) (elem O u s)).toScheme ≅ Spec (CommRingCat.of (f.equalizer g)) := by
  let e := actualZariskiLineSectionProj_globalEvalIso O u s hAff hOverlap hu
  let p := actualNodalTwoAttachmentSectionPinch q (U O u s) f g N D E hN hD h
  let z := Proj.basicOpenIsoSpec (G O u) (elem O u s)
    (show elem O u s ∈ G O u n from ⟨s, rfl⟩) hn
  exact z ≪≫ (Scheme.Spec.mapIso (e.trans p).toCommRingCatIso.op).symm

end WP.AlgebraicGeometry.MarkedCurves
