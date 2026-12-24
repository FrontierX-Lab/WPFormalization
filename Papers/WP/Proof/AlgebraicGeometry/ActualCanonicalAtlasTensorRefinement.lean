import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasFrameTensorSections
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineTensorReadoutComposition

/-! The actual tensor readout of an affine canonical frame composes
with the original affine chart refinement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped TensorProduct
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves


variable {R : Type} [Field R] {X : Scheme.{0}} [X.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of R)}
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) (x : X)
  {T U : Type} [CommRing T] [CommRing U] [Algebra (F x).ring T] [Algebra T U]
  [Algebra (F x).ring U] [IsScalarTower (F x).ring T U]

private abbrev A := (F x).ring
private abbrev a := CommRingCat.ofHom (algebraMap (A F x) T)
private abbrev b := CommRingCat.ofHom (algebraMap T U)
private abbrev u := (F x).toOriginal
private abbrev M := actualCanonicalModuleAtlasLine F

set_option maxHeartbeats 650000 in
-- The two actual affine readouts differ by the original iso associativity.
private theorem actualAffineTensorReadout_eq_atlas {Z : Type} [CommRing Z]
    [Algebra (F x).ring Z] (a : (F x).ring ⟶ CommRingCat.of Z)
    (ha : a.hom = algebraMap (F x).ring Z) :
    let := (F x).ground
    actualAffineTensorReadout (A := A F x) (Z := Z) (u F x) (M F) (F x).line.coefficientModule
      (actualCanonicalModuleAtlasLine_affineFrameIso F x) a ha =
    actualCanonicalModuleAtlasLine_affineFrameTensorIso F x (T := Z) a ha := by
  let := (F x).ground
  let g := (F x).toOriginal
  let E := actualCanonicalModuleAtlasLine_affineFrameIso F x
  let M₀ := actualCanonicalModuleAtlasLine F
  let L := (F x).line.coefficientModule
  let C := ((Scheme.Modules.pullbackComp (Spec.map a) g).app M₀).symm
  let D := (Scheme.Modules.pullback (Spec.map a)).mapIso E
  let B := affineTensorPullback (A := (F x).ring) (T := Z) a ha L
  change (C ≪≫ D) ≪≫ B = C ≪≫ D ≪≫ B
  exact Iso.trans_assoc C D B

set_option maxRecDepth 2450 in
set_option maxHeartbeats 2500000 in
-- Transport the actual affine frame along the supplied original scheme morphism equality.
/-- The actual readout transported to a given affine scheme map
commutes with further genuine affine pullback and tensor cancellation. -/
theorem actualCanonicalModuleAtlasLine_affineFrameTensorIso_refine
    (g : Spec (CommRingCat.of T) ⟶ X) (h : g = Spec.map (a F x (T := T)) ≫ u F x) :
    let := (F x).ground
    let a₀ : A F x ⟶ CommRingCat.of T := a F x (T := T)
    let b₀ : CommRingCat.of T ⟶ CommRingCat.of U := b (T := T) (U := U)
    let l := Spec.map b₀
    let N : ModuleCat.{0} (A F x) := (F x).line.coefficientModule
    let h₀ : Spec.map (a₀ ≫ b₀) ≫ u F x = l ≫ Spec.map a₀ ≫ u F x :=
      (congrArg (fun f ↦ f ≫ u F x) (Spec.map_comp a₀ b₀)).trans (Category.assoc _ _ _)
    let h₁ : l ≫ g = Spec.map (a₀ ≫ b₀) ≫ u F x :=
      (congrArg (fun f ↦ l ≫ f) h).trans h₀.symm
    ((Scheme.Modules.pullbackComp l g).app (M F)).symm ≪≫
      (Scheme.Modules.pullback l).mapIso ((Scheme.Modules.pullbackCongr h).app (M F) ≪≫
        actualCanonicalModuleAtlasLine_affineFrameTensorIso F x (T := T) a₀ rfl) ≪≫
      actualAffineTensorRefinementIso (T := T) (U := U) N =
    (Scheme.Modules.pullbackCongr h₁).app (M F) ≪≫
      actualCanonicalModuleAtlasLine_affineFrameTensorIso F x (T := U) (a₀ ≫ b₀)
        (IsScalarTower.algebraMap_eq (A F x) T U).symm := by
  let := (F x).ground
  let a₀ : A F x ⟶ CommRingCat.of T := a F x (T := T)
  let b₀ : CommRingCat.of T ⟶ CommRingCat.of U := b (T := T) (U := U)
  have h₁ := actualAffineTensorReadout_eq_atlas F x (Z := T) a₀ rfl
  have h₂ := actualAffineTensorReadout_eq_atlas F x (Z := U) (a₀ ≫ b₀)
    (IsScalarTower.algebraMap_eq (A F x) T U).symm
  have hr := actualAffineTensorReadout_refine (A := A F x) (T := T) (U := U)
    (u F x) (M F) (F x).line.coefficientModule (actualCanonicalModuleAtlasLine_affineFrameIso F x) g h
  dsimp only at hr ⊢
  rw [h₁, h₂] at hr
  exact hr

end WP.AlgebraicGeometry.MarkedCurves
