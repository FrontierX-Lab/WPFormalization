import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedCartierChart
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizationGenuineMarkLift
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedImmersionRange

/-! The actual field mark lifts to its original normalized component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 2100000 in
-- Choose the literal standard smooth affine chart of the original mark.
/-- Over a field the original mark is a smooth point of relative dimension one. -/
private theorem marked_point_smooth {K : Type} [Field K] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g n) (k : Fin n)
    (x : Spec (CommRingCat.of K)) :
    SmoothAt F.prestable.projection (F.prestable.marks k x) := by
  obtain ⟨C⟩ := stableMarkedAffineSectionChart_exists F k x
  let R := Γ(Spec (CommRingCat.of K), C.baseOpen)
  let A := C.ring
  let j := C.baseAffine.fromSpec
  let p := F.prestable.projection
  let G := cartesianStableFamily F j
  let : Algebra R A := C.ground.hom.toAlgebra
  let : Algebra.IsStandardSmooth R A := C.standardSmooth
  let sectionMap : A →ₐ[R] R := {
    C.sectionRing.hom with
    commutes' r := congrArg (fun m : R ⟶ R => m r) C.sectionRing_ground }
  let v : Spec A ⟶ G.prestable.curve :=
    pullback.lift C.intoCurve (Spec.map C.ground) C.intoCurve_ground
  have hv₀ : v ≫ pullback.fst p j = C.intoCurve := pullback.lift_fst _ _ _
  have hv₁ : v ≫ pullback.snd p j = Spec.map C.ground := pullback.lift_snd _ _ _
  let : IsOpenImmersion (v ≫ pullback.fst p j) := hv₀.symm ▸ C.open_intoCurve
  let : IsOpenImmersion v := IsOpenImmersion.of_comp v (pullback.fst p j)
  have hs : Spec.map C.sectionRing ≫ v = G.prestable.marks k := by
    apply pullback.hom_ext
    · rw [Category.assoc, hv₀, C.intoCurve_mark]
      exact (cartesianMarks_fst p j F.prestable.marks F.prestable.section_eq k).symm
    · rw [Category.assoc, hv₁, ← Spec.map_comp, C.sectionRing_ground, Spec.map_id R]
      exact (G.prestable.section_eq k).symm
  let x₀ := C.baseAffine.isoSpec.hom ⟨x, C.point_mem⟩
  obtain ⟨_, _, _, _, ⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := R) (S := A)
  let : Algebra.IsStandardSmoothOfRelativeDimension P.dimension R A :=
    P.isStandardSmoothOfRelativeDimension rfl
  have hDim := stableMarkedAffineChart_relativeDimension_eq_one (d := P.dimension)
    sectionMap G k v x₀ hv₁ hs
  let : Algebra.IsStandardSmoothOfRelativeDimension 1 R A :=
    hDim ▸ P.isStandardSmoothOfRelativeDimension rfl
  let : SmoothOfRelativeDimension 1 (Spec.map C.ground) := by
    apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr inferInstance)
  let : SmoothOfRelativeDimension 0 j := inferInstance
  let a := Spec.map C.sectionRing x₀
  have hx : j x₀ = x := by
    change (C.baseAffine.isoSpec.hom ≫ C.baseAffine.fromSpec) ⟨x, C.point_mem⟩ = x
    exact congrArg (fun f : C.baseOpen.toScheme ⟶ Spec (CommRingCat.of K) =>
      f ⟨x, C.point_mem⟩) C.baseAffine.isoSpec_hom_fromSpec
  have ha : C.intoCurve a = F.prestable.marks k x :=
    (congrArg (fun t : Spec R ⟶ F.prestable.curve => t x₀) C.intoCurve_mark).trans
      (congrArg (F.prestable.marks k) hx)
  refine ⟨Spec A, C.intoCurve, C.open_intoCurve, a, ha, ?_⟩
  rw [C.intoCurve_ground]
  exact add_zero 1 ▸ inferInstanceAs (SmoothOfRelativeDimension (1 + 0) (Spec.map C.ground ≫ j))

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {g m : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g m) (k : Fin m)
    (D : IrreducibleComponent F.prestable.curve)

set_option maxRecDepth 3500 in
set_option maxHeartbeats 2900000 in
-- Lift the entire original field-valued mark through the finite normalization.
/-- A mark whose closed point belongs to the given original component
lifts through its actual normalization and is smooth on the original curve. -/
theorem actualStableFieldMark_lift_on_normalizedComponent
    [IsProper F.prestable.projection]
    (hD : F.prestable.marks k (IsLocalRing.closedPoint K) ∈ D.val) :
    (∃ t : Spec (CommRingCat.of K) ⟶ actualIntegralSchemeNormalization
      (actualReducedCurveComponent D),
      t ≫ actualIntegralSchemeNormalizationMap (actualReducedCurveComponent D) ≫
        actualReducedCurveComponentι D = F.prestable.marks k) ∧
    SmoothAt F.prestable.projection (F.prestable.marks k (IsLocalRing.closedPoint K)) := by
  let A := actualReducedCurveComponent D
  let i := actualReducedCurveComponentι D
  let p := F.prestable.projection
  let s := F.prestable.marks k
  let z := IsLocalRing.closedPoint K
  let v := actualIntegralSchemeNormalizationMap A
  let _ : IsClosedImmersion s := isClosedImmersion_of_comp_eq_id p s (F.prestable.section_eq k)
  let _ : Subsingleton ↥(Spec (CommRingCat.of K)) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField K)
  have hRange : Set.range i = D.val := by
    change Set.range (actualReducedCurveComponentι D) = _
    rw [actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
    rfl
  have hIn : Set.range s ⊆ Set.range i := by
    rintro _ ⟨w, rfl⟩
    rw [hRange, show w = z from Subsingleton.elim _ _]
    exact hD
  obtain ⟨a, ha⟩ := reducedClosedImmersion_exists_lift_of_range_subset s i hIn
  let _ : IsFinite v := actualIntegralSchemeNormalizationMap_finite (i ≫ p)
  let _ : Surjective v := actualIntegralSchemeNormalizationMap_surjective (i ≫ p)
  obtain ⟨t, ht⟩ := actualFiniteSurjective_lift_fieldPoint v a
  exact ⟨⟨t, (Category.assoc t v i).symm.trans ((congrArg (· ≫ i) ht).trans ha)⟩,
    marked_point_smooth F k z⟩

end WP.AlgebraicGeometry.MarkedCurves
