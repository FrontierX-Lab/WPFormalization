import Papers.WP.Proof.AlgebraicGeometry.ActualAffineIdealDualProjDiagram
import Papers.WP.Proof.AlgebraicGeometry.AffineOpenGluedProjectionProper
import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjProper
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The actual global relative Proj of the dual of the original closed mark's
defining ideal. Each local model remains over the same original affine chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace.Opens

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} [IsLocallyNoetherian X] (I : X.IdealSheafData)
private abbrev F := actualAffineIdealDualProjDiagram I
private abbrev p := actualAffineIdealDualProjDiagramProjection I
private abbrev J := X.affineOpens

instance actualAffineIdealDualProjDiagram_isOpenImmersion {i j : J (X := X)} (f : i ⟶ j) :
    IsOpenImmersion ((F I).map f) := by
  let h : i.val ≤ j.val := leOfHom f
  let a := X.presheaf.map (homOfLE h).op
  have ha : IsOpenImmersion (Spec.map a) :=
    affineOpenCoefficientRestriction_isOpenImmersion (U := j.val) (V := i.val)
      j.property i.property h
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (actualAffineIdealDualProj_restriction_isPullback I (leOfHom f)).flip ha

/-- Every actual ideal-dual Proj transition has the literal inverse-image open. -/
theorem actualAffineIdealDualProjDiagram_opensRange {i j : J (X := X)} (f : i ⟶ j) :
    ((F I).map f).opensRange = (p I).app j ⁻¹ᵁ i.val := by
  let h : i.val ≤ j.val := leOfHom f
  let r := Spec.map (X.presheaf.map (homOfLE h).op)
  have : IsOpenImmersion r := affineOpenCoefficientRestriction_isOpenImmersion (U := j.val) (V := i.val)
    j.property i.property h
  have D : IsPullback ((F I).map f) (actualAffineIdealDualProj_toBase I i)
      (actualAffineIdealDualProj_toBase I j) r :=
    actualAffineIdealDualProj_restriction_isPullback I (leOfHom f)
  have hEq := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback D.flip
    (⊤ : (Spec Γ(X, i.val)).Opens)
  simp only [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange] at hEq
  change ((F I).map f).opensRange = (actualAffineIdealDualProj_toBase I j ≫ j.property.fromSpec) ⁻¹ᵁ i.val
  have hr : j.property.fromSpec ⁻¹ᵁ i.val = r.opensRange := by
    have hrange : j.property.fromSpec ''ᵁ r.opensRange = i.val := by
      apply TopologicalSpace.Opens.ext
      change Set.image j.property.fromSpec (Set.range r) = (i.val : Set X)
      rw [← Set.range_comp]
      change Set.range (r ≫ j.property.fromSpec) = (i.val : Set X)
      rw [j.property.map_fromSpec i.property, i.property.range_fromSpec]
    calc
      _ = j.property.fromSpec ⁻¹ᵁ (j.property.fromSpec ''ᵁ r.opensRange) :=
        congrArg (j.property.fromSpec ⁻¹ᵁ ·) hrange.symm
      _ = _ := j.property.fromSpec.preimage_image_eq r.opensRange
  rw [Scheme.Hom.comp_preimage, hr]
  exact hEq

variable [IsAffineHom (pullback.diagonal (terminal.from X))]

instance actualAffineIdealDualProjDiagram_isLocallyDirected : (F I ⋙ Scheme.forget).IsLocallyDirected :=
  affineOpenSchemeDiagram_isLocallyDirected (F I) (p I) (fun f => actualAffineIdealDualProjDiagram_opensRange I f)

/-- The global actual scheme built from the symmetric algebra of the original ideal dual. -/
abbrev actualIdealDualRelativeProj : Scheme := affineOpenGluedScheme (F I)

/-- The canonical projection to the original scheme carrying the defining ideal. -/
def actualIdealDualRelativeProj_toBase : actualIdealDualRelativeProj I ⟶ X :=
  affineOpenGluedProjection (F I) (p I)

/-- The actual global construction restricts to the original affine ideal dual. -/
theorem actualIdealDualRelativeProj_chart_isPullback (i : X.affineOpens) :
    IsPullback (colimit.ι (F I) i) (actualAffineIdealDualProj_toBase I i)
      (actualIdealDualRelativeProj_toBase I) i.property.fromSpec :=
  affineOpenGluedProjection_chart_isPullback (F I) (p I)
    (fun f => actualAffineIdealDualProjDiagram_opensRange I f)
    (actualAffineIdealDualProj_toBase I) (fun _ => rfl) i

/-- The global projectivization of the genuine ideal dual is proper over the original scheme. -/
theorem actualIdealDualRelativeProj_toBase_isProper : IsProper (actualIdealDualRelativeProj_toBase I) :=
  affineOpenGluedProjection_isProper (F I) (p I)
    (fun f => actualAffineIdealDualProjDiagram_opensRange I f)
    (actualAffineIdealDualProj_toBase I) (fun _ => rfl)
    (fun i => @intrinsicSymmetricProj_toBase_isProper Γ(X, i.val) (Module.Dual Γ(X, i.val) (I.ideal i))
      _ _ _ (actualAffineIdealDual_finite I i))

variable {B : Scheme.{0}} (mark : B ⟶ X)

/-- The actual global relative Proj of the ideal dual of the original marking. -/
abbrev actualMarkedIdealDualRelativeProj : Scheme := actualIdealDualRelativeProj mark.ker

/-- The global projection is to the original marked total scheme. -/
abbrev actualMarkedIdealDualRelativeProj_toBase : actualMarkedIdealDualRelativeProj mark ⟶ X :=
  actualIdealDualRelativeProj_toBase mark.ker

/-- The actual relative Proj of the closed mark's ideal dual is proper over
the original total scheme. -/
theorem actualMarkedIdealDualRelativeProj_toBase_isProper :
    IsProper (actualMarkedIdealDualRelativeProj_toBase mark) :=
  actualIdealDualRelativeProj_toBase_isProper mark.ker

omit [IsLocallyNoetherian X] [IsAffineHom (pullback.diagonal (terminal.from X))] in
/-- On an affine open, the marked ideal is the actual kernel of the
original restriction map on rings. -/
theorem actualMarkedDefiningIdeal_eq_kernel [IsClosedImmersion mark] (i : X.affineOpens) :
    mark.ker.ideal i = RingHom.ker (mark.app i.val).hom := mark.ker_apply i

end WP.AlgebraicGeometry.MarkedCurves
