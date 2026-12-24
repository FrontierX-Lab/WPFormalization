import Papers.WP.Proof.AlgebraicGeometry.ActualNodeLaurentSmoothDimensionOne
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineRelativeNodeChartMaps
import Papers.WP.Proof.AlgebraicGeometry.ActualNoetherianSmoothAtEtaleDescent

/-! The two original branch opens of a true relative node chart map into the
smooth locus of the original family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable (C : Type) [CommRing C]

private abbrev N (a : C) := NodeTensor.CoordinateRing C a
private abbrev branchInclusion (a : C) (right : Bool) :=
  Spec.algebraMap (N C a) (BranchLocalization a right)

private abbrev nodeProjection (a : C) := Spec.algebraMap C (N C a)

/-- Inverting either actual branch coordinate makes the original node
projection smooth of relative dimension one over its coefficient ring. -/
theorem actualUniversalNodeBranchProjection_smooth (a : C) (right : Bool) :
    SmoothOfRelativeDimension 1 (branchInclusion C a right ≫ nodeProjection C a) := by
  let τ := branchLocalizationIso a right
  let e := Scheme.Spec.mapIso τ.symm.toRingEquiv.toCommRingCatIso.op
  let q := Spec.algebraMap C (LaurentPolynomial C)
  have hq : SmoothOfRelativeDimension 1 q := by
    have h := expandedMarkChart_smoothOfRelativeDimensionOne (1 : C) (1 : C)
    rwa [expandedMarkChart_toCoefficientBase] at h
  let : SmoothOfRelativeDimension 1 q := hq
  have he : branchInclusion C a right ≫ nodeProjection C a = e.hom ≫ q := by
    change Spec.algebraMap (N C a) (BranchLocalization a right) ≫
      Spec.algebraMap C (N C a) = Spec.map (CommRingCat.ofHom τ.symm.toRingHom) ≫ q
    unfold Spec.algebraMap q
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext fun b =>
      (IsScalarTower.algebraMap_apply C (N C a) (BranchLocalization a right) b).symm.trans
        (τ.symm.commutes b).symm
  rw [he]
  exact HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension 1) e.hom q hq

section Relative

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
  [IsLocallyNoetherian (Spec (CommRingCat.of R))]
  {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFinitePresentation p]
  (L : ActualAffineRelativeNodeChartMaps R C B)
  (u : Spec (CommRingCat.of B) ⟶ X) [Etale u]

set_option maxHeartbeats 1700000 in
-- The actual chosen branch localization and the chart share their Cartesian lift.
/-- On the true relative node chart, a point on either original branch open
maps into the smooth locus of the original relative morphism. -/
theorem actualRelativeNodeChart_branchImage_mem_smoothLocus
    (hu : u ≫ p = Spec.algebraMap R B) (right : Bool) (x : Spec (CommRingCat.of B))
    (hx : L.coordinate (branchCoordinate L.smoothing right) ∉ x.asIdeal) :
    u x ∈ p.smoothLocus := by
  let a := L.smoothing
  let g := Spec.map (CommRingCat.ofHom L.coordinate)
  let k := branchInclusion C a right
  let v := Spec.map (CommRingCat.ofHom L.coefficient)
  let q := nodeProjection C a
  let : Etale g := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr L.coordinate_etale
  let : Etale v := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr L.coefficient_etale
  let : IsOpenImmersion k := IsOpenImmersion.of_isLocalization (branchCoordinate a right)
  have hy : g x ∈ Set.range k := by
    let b : N C a := branchCoordinate a right
    let y : PrimeSpectrum (N C a) := g x
    have hRange : Set.range k = (↑(PrimeSpectrum.basicOpen b) : Set (PrimeSpectrum (N C a))) :=
      PrimeSpectrum.localization_away_comap_range (BranchLocalization a right) b
    rw [hRange]
    exact (PrimeSpectrum.mem_basicOpen b y).mpr hx
  obtain ⟨z, hz⟩ := hy
  obtain ⟨t, ht, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := k) x z hz.symm
  let m := pullback.fst g k ≫ u
  let : Etale m := inferInstanceAs (Etale (pullback.fst g k ≫ u))
  have hGround : g ≫ q ≫ v = Spec.algebraMap R B := by
    change Spec.map (CommRingCat.ofHom L.coordinate) ≫ Spec.algebraMap C (N C a) ≫
      Spec.map (CommRingCat.ofHom L.coefficient) = Spec.algebraMap R B
    unfold Spec.algebraMap
    rw [← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext L.ground_eq)
  have hm : m ≫ p = (pullback.snd g k ≫ (k ≫ q)) ≫ v := by
    change (pullback.fst g k ≫ u) ≫ p = _
    rw [Category.assoc, hu, ← hGround, ← pullback.condition_assoc, Category.assoc, Category.assoc]
  let : SmoothOfRelativeDimension 0 (pullback.snd g k) :=
    (Etale.iff_smoothOfRelativeDimension_zero _).mp inferInstance
  let : SmoothOfRelativeDimension 1 (k ≫ q) := actualUniversalNodeBranchProjection_smooth C a right
  let : SmoothOfRelativeDimension 0 v :=
    (Etale.iff_smoothOfRelativeDimension_zero _).mp inferInstance
  let : SmoothOfRelativeDimension 1 (m ≫ p) := by
    rw [hm]
    exact inferInstanceAs (SmoothOfRelativeDimension ((0 + 1) + 0) _)
  have h := actual_mem_smoothLocus_of_etale_relativeOne p m t
  change (pullback.fst g k ≫ u) t ∈ p.smoothLocus at h
  rwa [Scheme.Hom.comp_apply, ht] at h

end Relative

end WP.AlgebraicGeometry.UniversalSmoothing
