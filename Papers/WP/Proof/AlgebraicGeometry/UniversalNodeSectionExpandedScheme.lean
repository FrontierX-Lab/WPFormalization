import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeSectionExpansion
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! The actual scheme glued from the marked expansion charts of a node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B]

private def overlapToChart (a : B) (right : Bool) :
    Spec (CommRingCat.of (LaurentPolynomial B)) ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing B a)) :=
  Spec.map (CommRingCat.ofHom (overlapMap a right).toRingHom)

private theorem overlapToChart_factor (a : B) (right : Bool) :
    overlapToChart a right =
      Spec.map (CommRingCat.ofHom (branchLocalizationIso a right).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (NodeTensor.CoordinateRing B a) (BranchLocalization a right))) := by
  rw [overlapToChart, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom (branchLocalizationIso_toAlgHom_comp a right).symm

instance (a : B) (right : Bool) : IsOpenImmersion (overlapToChart a right) := by
  rw [overlapToChart_factor a right]
  let i : CommRingCat.of (BranchLocalization a right) ≅ CommRingCat.of (LaurentPolynomial B) :=
    (branchLocalizationIso a right).toRingEquiv.toCommRingCatIso
  let : IsIso (CommRingCat.ofHom (branchLocalizationIso a right).toRingHom) :=
    show IsIso i.hom from inferInstance
  exact inferInstance

variable (u v : B)

/-- The expanded curve is the scheme pushout over the two genuine principal opens. -/
def expandedCurve : Scheme :=
  pushout (overlapToChart v false) (overlapToChart u true)

/-- The literal contraction glues the two chart maps into the original affine node. -/
def contraction : expandedCurve u v ⟶ Spec (CommRingCat.of (OriginalRing u v)) :=
  pushout.desc (Spec.map (CommRingCat.ofHom (contractLeft u v).toRingHom))
    (Spec.map (CommRingCat.ofHom (contractRight u v).toRingHom)) (by
      rw [overlapToChart, overlapToChart, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      exact congrArg AlgHom.toRingHom (contract_agrees_on_overlap u v))

private def overlapMark : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of (LaurentPolynomial B)) :=
  Spec.map (CommRingCat.ofHom (laurentMark B).toRingHom)

/-- The open Laurent chart in the actual expanded node. -/
def expandedMarkChart : Spec (CommRingCat.of (LaurentPolynomial B)) ⟶ expandedCurve u v :=
  overlapToChart v false ≫ pushout.inl _ _

instance : IsOpenImmersion (expandedMarkChart u v) := by
  let f := overlapToChart v false
  let g := overlapToChart u true
  have h : IsOpenImmersion (pushout.inl f g) := by
    change IsOpenImmersion (colimit.ι (span f g) WalkingSpan.left)
    infer_instance
  change IsOpenImmersion (f ≫ pushout.inl f g)
  infer_instance

/-- The marked section through the Laurent chart evaluates the exceptional coordinate at one. -/
def expandedMark : Spec (CommRingCat.of B) ⟶ expandedCurve u v :=
  overlapMark ≫ expandedMarkChart u v

/-- The same section can be read from the second chart by the actual pushout relation. -/
theorem expandedMark_right :
    expandedMark u v = overlapMark ≫ overlapToChart u true ≫ pushout.inr _ _ := by
  rw [expandedMark, expandedMarkChart, pushout.condition]

/-- The expanded marking contracts to the original chosen section, as a morphism of schemes. -/
theorem expandedMark_contract :
    expandedMark u v ≫ contraction u v = Spec.map (CommRingCat.ofHom (originalMark u v).toRingHom) := by
  rw [expandedMark, expandedMarkChart, contraction]
  simp only [Category.assoc, pushout.inl_desc]
  rw [overlapToChart, overlapMark, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom (laurentMark_contractLeft u v)

/-- The expanded node retains the coefficient scheme of the original chosen point. -/
def expandedProjection : expandedCurve u v ⟶ Spec (CommRingCat.of B) :=
  contraction u v ≫ Spec.map (CommRingCat.ofHom (algebraMap B (OriginalRing u v)))

/-- The actual expanded mark is a section of the expanded family. -/
theorem expandedMark_section : expandedMark u v ≫ expandedProjection u v = 𝟙 _ := by
  rw [expandedProjection, ← Category.assoc, expandedMark_contract, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext fun a => (originalMark u v).commutes a

private theorem expandedMarkChart_ground :
    expandedMarkChart u v ≫ expandedProjection u v =
      Spec.map (CommRingCat.ofHom (algebraMap B (LaurentPolynomial B))) := by
  rw [expandedMarkChart, expandedProjection, contraction]
  simp only [Category.assoc, pushout.inl_desc_assoc]
  rw [overlapToChart, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext fun a => ((leftOverlap v).comp (contractLeft u v)).commutes a

/-- The literal Laurent overlap uses the original coefficient morphism. -/
theorem expandedMarkChart_toCoefficientBase : expandedMarkChart u v ≫ expandedProjection u v =
    Spec.map (CommRingCat.ofHom (algebraMap B (LaurentPolynomial B))) := expandedMarkChart_ground u v

/-- The actual open neighborhood of the expanded mark is smooth over the coefficient scheme. -/
theorem expandedMarkChart_smooth : Smooth (expandedMarkChart u v ≫ expandedProjection u v) := by
  rw [expandedMarkChart_ground u v, HasRingHomProperty.Spec_iff (P := @Smooth)]
  let : IsScalarTower B (Polynomial B) (LaurentPolynomial B) :=
    IsScalarTower.of_algebraMap_eq fun c => (Polynomial.toLaurent_C c).symm
  let : Algebra.Smooth B (Polynomial B) := ⟨inferInstance, inferInstance⟩
  let : Algebra.Smooth (Polynomial B) (LaurentPolynomial B) :=
    Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial B)
  have h : Algebra.Smooth B (LaurentPolynomial B) :=
    Algebra.Smooth.comp B (Polynomial B) (LaurentPolynomial B)
  exact (RingHom.smooth_algebraMap (R := B) (S := LaurentPolynomial B)).2 h

private theorem expandedLeftChart_ground :
    pushout.inl (overlapToChart v false) (overlapToChart u true) ≫ expandedProjection u v =
      Spec.map (CommRingCat.ofHom (algebraMap B (LeftChart v))) := by
  simp only [expandedProjection, contraction, pushout.inl_desc_assoc, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (contractLeft u v).commutes

private theorem expandedRightChart_ground :
    pushout.inr (overlapToChart v false) (overlapToChart u true) ≫ expandedProjection u v =
      Spec.map (CommRingCat.ofHom (algebraMap B (RightChart u))) := by
  simp only [expandedProjection, contraction, pushout.inr_desc_assoc, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (contractRight u v).commutes

private def expandedAffineCover : (expandedCurve u v).OpenCover :=
  Scheme.IsLocallyDirected.openCover (span (overlapToChart v false) (overlapToChart u true))

private theorem expandedAffineCover_zero :
    (expandedAffineCover u v).f WalkingSpan.zero = expandedMarkChart u v := by
  exact (colimit.w (span (overlapToChart v false) (overlapToChart u true)) WalkingSpan.Hom.fst).symm

private theorem nodeChart_flat (a : B) :
    Flat (Spec.map (CommRingCat.ofHom (algebraMap B (NodeTensor.CoordinateRing B a)))) := by
  rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
  let : Module.Free B (NodeTensor.CoordinateRing B a) := Module.Free.of_basis (NodeLaurent.nodeBasis B a)
  infer_instance

private theorem nodeChart_locallyOfFinitePresentation (a : B) :
    LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap B (NodeTensor.CoordinateRing B a)))) := by
  rw [LocallyOfFinitePresentation.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finitePresentation_algebraMap]
  apply Algebra.FinitePresentation.quotient
  change (Ideal.span {NodeTensor.equation B a}).FG
  exact Submodule.fg_span_singleton _

/-- The actual expanded node is flat over the coefficient scheme over every ring. -/
theorem expandedProjection_flat : Flat (expandedProjection u v) := by
  apply IsZariskiLocalAtSource.of_openCover (expandedAffineCover u v)
  intro j
  match j with
  | WalkingSpan.zero =>
      rw [expandedAffineCover_zero]
      let : Smooth (expandedMarkChart u v ≫ expandedProjection u v) := expandedMarkChart_smooth u v
      infer_instance
  | WalkingSpan.left =>
      change Flat (pushout.inl (overlapToChart v false) (overlapToChart u true) ≫ expandedProjection u v)
      rw [expandedLeftChart_ground]
      exact nodeChart_flat v
  | WalkingSpan.right =>
      change Flat (pushout.inr (overlapToChart v false) (overlapToChart u true) ≫ expandedProjection u v)
      rw [expandedRightChart_ground]
      exact nodeChart_flat u

/-- The actual expanded node is locally finitely presented over every coefficient ring. -/
theorem expandedProjection_locallyOfFinitePresentation : LocallyOfFinitePresentation (expandedProjection u v) := by
  apply IsZariskiLocalAtSource.of_openCover (expandedAffineCover u v)
  intro j
  match j with
  | WalkingSpan.zero =>
      rw [expandedAffineCover_zero]
      let : Smooth (expandedMarkChart u v ≫ expandedProjection u v) := expandedMarkChart_smooth u v
      infer_instance
  | WalkingSpan.left =>
      change LocallyOfFinitePresentation
        (pushout.inl (overlapToChart v false) (overlapToChart u true) ≫ expandedProjection u v)
      rw [expandedLeftChart_ground]
      exact nodeChart_locallyOfFinitePresentation v
  | WalkingSpan.right =>
      change LocallyOfFinitePresentation
        (pushout.inr (overlapToChart v false) (overlapToChart u true) ≫ expandedProjection u v)
      rw [expandedRightChart_ground]
      exact nodeChart_locallyOfFinitePresentation u

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
