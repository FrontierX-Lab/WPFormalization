import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableModelConstructibleStratum

/-! Descent of actual prestable field tests from the image of an arbitrary
scalar extension. No section of the original curve is necessary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X S : Scheme.{0}} {g : ℕ}

/-- A genuine dimension-one prestable field fibre is nonempty independently
of whether it carries any markings. -/
theorem actualPrestableFieldFibre_nonempty {K : Type} [Field K]
    {p : X ⟶ Spec (CommRingCat.of K)} (h : PrestableFieldFibre p g) : Nonempty ↥X := by
  have hn : 0 ≤ topologicalKrullDim X := by rw [h.dimension]; exact zero_le_one
  obtain ⟨Z⟩ : Nonempty (IrreducibleCloseds X) := Order.krullDim_nonneg_iff.mp hn
  obtain ⟨x, _⟩ := Z.isIrreducible'.nonempty
  exact ⟨x⟩

/-- The original nodal fibre recovers its constants and genus from any
single field extension on which it is prestable. -/
theorem actualPrestableFieldFibre_of_nodal_fieldExtension
    (p : X ⟶ S) [IsProper p] (hp : HasActualNodalFieldFibres p)
    {K L : Type} [Field K] [Field L] (y : Spec (CommRingCat.of K) ⟶ S)
    (b : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    (h : PrestableFieldFibre (pullback.snd p (b ≫ y)) g) :
    Nonempty (PrestableFieldFibre (pullback.snd p y) g) := by
  let bRing : CommRingCat.of K ⟶ CommRingCat.of L := Spec.preimage b
  let : Algebra K L := bRing.hom.toAlgebra
  have hb : Spec.map (CommRingCat.ofHom (algebraMap K L)) = b := by
    rw [RingHom.algebraMap_toAlgebra]
    exact Spec.map_preimage b
  have h' : PrestableFieldFibre (pullback.snd p
      (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ y)) g := hb.symm ▸ h
  obtain ⟨z⟩ := actualPrestableFieldFibre_nonempty h'
  let : Nonempty ↥(pullback p y) := ⟨actualFibreFieldProjection (L := L) p y z⟩
  let hH1 := actualProperFibreGenusData_fieldChange (L := L) p y
  exact ⟨{
    proper := inferInstance
    dimension := actualProperNodalFieldFibre_dimension_eq_one p hp y
    constants := actualProperFibreConstants_of_fieldChange (L := L) p y h'.constants
    finiteH1 := hH1.1.mp h'.finiteH1
    genus := hH1.2.symm.trans h'.genus
    nodal := hp K y }⟩

private abbrev base (A : Type) [CommRing A] := Spec (CommRingCat.of A)

set_option maxHeartbeats 1600000 in
-- Descend along the residue field at a common point of the two scalar bases.
/-- A locus of prestable field fibres upstairs maps into the actual prestable
field locus of the downstairs nodal model. -/
theorem actualPrestableModelFieldLocus_image_subset {A B : Type} [CommRing A] [CommRing B]
    (p : X ⟶ base A) [IsProper p] (hp : HasActualNodalFieldFibres p)
    (u : base B ⟶ base A) :
    u '' actualPrestableModelFieldLocus (pullback.fst u p) g ⊆
      actualPrestableModelFieldLocus p g := by
  rintro _ ⟨x, hx, rfl⟩ K _ y hy
  obtain ⟨w, hw, _⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := u) (g := y) x (IsLocalRing.closedPoint K) hy.symm
  let Z := pullback u y
  let L := Z.residueField w
  let v := Z.fromSpecResidueField w
  let a := v ≫ pullback.fst u y
  let b := v ≫ pullback.snd u y
  have ha : a (IsLocalRing.closedPoint L) = x := by
    change pullback.fst u y (Z.fromSpecResidueField w _) = _
    rw [Z.fromSpecResidueField_apply, hw]
  have hab : a ≫ u = b ≫ y := by simp only [a, b, Category.assoc, pullback.condition]
  obtain ⟨P⟩ := hx L a ha
  let H := (IsPullback.of_hasPullback (pullback.fst u p) a).paste_horiz
    (IsPullback.of_hasPullback u p).flip
  have Q := prestableFieldFibre_of_iso P H.isoPullback.symm H.isoPullback_inv_snd
  rw [hab] at Q
  exact actualPrestableFieldFibre_of_nodal_fieldExtension p hp y b Q

end WP.AlgebraicGeometry.MarkedCurves
