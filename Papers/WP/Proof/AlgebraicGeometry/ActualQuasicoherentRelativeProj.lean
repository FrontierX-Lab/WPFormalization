import Papers.WP.Proof.AlgebraicGeometry.ActualAffineOpenProjDiagram
import Papers.WP.Proof.AlgebraicGeometry.AffineOpenGluedProjectionProper
import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjProper

/-! The relative Proj of the actual symmetric algebra of a quasi-coherent
module on a scheme with affine diagonal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace.Opens

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} (M : X.Modules) [M.IsQuasicoherent]
private abbrev F := actualAffineOpenProjDiagram M
private abbrev p := actualAffineOpenProjDiagramProjection M
private abbrev J := X.affineOpens
private abbrev U (i : J (X := X)) : X.Opens := i.val
private abbrev A (i : J (X := X)) := Γ(X, U i)
private abbrev N (i : J (X := X)) := Γ(M, U i)
private abbrev p₀ (i : J (X := X)) := intrinsicSymmetricProj_toBase (A i) (N M i)

instance actualAffineOpenProjDiagram_isOpenImmersion {i j : J (X := X)} (f : i ⟶ j) :
    IsOpenImmersion ((F M).map f) := by
  let a := X.presheaf.map (homOfLE (show i.val ≤ j.val from leOfHom f)).op
  have ha : IsOpenImmersion (Spec.map a) :=
    affineOpenCoefficientRestriction_isOpenImmersion (U := j.val) (V := i.val)
      j.property i.property (show i.val ≤ j.val from leOfHom f)
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (actualAffineOpenProjDiagram_cartesian M f).flip ha

/-- An actual affine-open transition gives precisely the preimage of the smaller original open. -/
theorem actualAffineOpenProjDiagram_opensRange {i j : J (X := X)} (f : i ⟶ j) :
    ((F M).map f).opensRange = (p M).app j ⁻¹ᵁ U i := by
  let h : i.val ≤ j.val := leOfHom f
  let r := Spec.map (X.presheaf.map (homOfLE h).op)
  have : IsOpenImmersion r := affineOpenCoefficientRestriction_isOpenImmersion (U := j.val) (V := i.val)
    j.property i.property h
  have D : IsPullback ((F M).map f) (p₀ M i) (p₀ M j) r :=
    actualAffineOpenProjDiagram_cartesian M f
  have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback D.flip
    (⊤ : (Spec (A i)).Opens)
  simp only [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange] at h
  change ((F M).map f).opensRange = (p₀ M j ≫ j.property.fromSpec) ⁻¹ᵁ U i
  have hr : j.property.fromSpec ⁻¹ᵁ U i = r.opensRange := by
    have hrange : j.property.fromSpec ''ᵁ r.opensRange = U i := by
      apply TopologicalSpace.Opens.ext
      change Set.image j.property.fromSpec (Set.range r) = (i.val : Set X)
      rw [← Set.range_comp]
      change Set.range (r ≫ j.property.fromSpec) = (i.val : Set X)
      rw [j.property.map_fromSpec i.property, i.property.range_fromSpec]
    rw [← hrange, j.property.fromSpec.preimage_image_eq]
  rw [Scheme.Hom.comp_preimage, hr]
  exact h

variable [IsAffineHom (pullback.diagonal (terminal.from X))]

instance actualAffineOpenProjDiagram_isLocallyDirected :
    (F M ⋙ Scheme.forget).IsLocallyDirected :=
  affineOpenSchemeDiagram_isLocallyDirected (F M) (p M) (fun f => actualAffineOpenProjDiagram_opensRange M f)

/-- The actual global scheme obtained by gluing the local projective spectra of the module. -/
abbrev actualQuasicoherentRelativeProj : Scheme :=
  affineOpenGluedScheme (F M)

/-- The canonical morphism from the glued projectivization to the original scheme. -/
def actualQuasicoherentRelativeProj_toBase : actualQuasicoherentRelativeProj M ⟶ X :=
  affineOpenGluedProjection (F M) (p M)

/-- Every original affine chart of the global scheme is the actual Cartesian restriction. -/
theorem actualQuasicoherentRelativeProj_chart_isPullback (i : J (X := X)) :
    IsPullback (colimit.ι (F M) i) (p₀ M i) (actualQuasicoherentRelativeProj_toBase M)
      i.property.fromSpec := by
  exact affineOpenGluedProjection_chart_isPullback (F M) (p M)
    (fun f => actualAffineOpenProjDiagram_opensRange M f) (p₀ M) (fun _ => rfl) i

/-- If the actual section module on each affine open is finite, its global
projectivization is proper over the original base. -/
theorem actualQuasicoherentRelativeProj_toBase_isProper
    (hFinite : ∀ i : J (X := X), Module.Finite (A i) (N M i)) :
    IsProper (actualQuasicoherentRelativeProj_toBase M) := by
  exact affineOpenGluedProjection_isProper (F M) (p M)
    (fun f => actualAffineOpenProjDiagram_opensRange M f) (p₀ M) (fun _ => rfl)
    (fun i => @intrinsicSymmetricProj_toBase_isProper (A i) (N M i) _ _ _ (hFinite i))

end WP.AlgebraicGeometry.MarkedCurves
