import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableLocalFiniteLine
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyFiniteLineAfterLocalCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableModelConstructibleStratum

/-! A prestable family over a Noetherian local complex algebra is stable
if its closed geometric fibres have finite marked automorphism groups. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog

variable {g n : ℕ} {S T : Scheme.{0}}

private abbrev SP (D : Type) [CommRing D] := Spec (CommRingCat.of D)

theorem finite_image (F : PointedPrestableFamily S g n) (b : T ⟶ S)
    (h : HasFiniteGeometricAutomorphisms (cartesianPrestableFamily F b))
    {K : Type} [Field K] (y : SP K ⟶ S) (hy : y (IsLocalRing.closedPoint K) ∈ Set.range b) :
    ActualFibreFinite F y := by
  let E := pullbackSymmetry F.projection b
  let G : StableMarkedCurveFamily T g n := ⟨cartesianPrestableFamily F b, h⟩
  apply actualStableScalarModel_finiteMarkedAutomorphisms_at_image G b F.projection E
    (pullbackSymmetry_hom_comp_fst _ _) F.marks F.section_eq _ y hy
  intro i
  rw [show E.hom = (pullbackSymmetry _ _).hom from rfl, pullbackSymmetry_hom_comp_snd]
  exact cartesianMarks_fst F.projection b F.marks F.section_eq i

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra ℂ R]
    (F : PointedPrestableFamily (SP R) g n)

theorem stable_local (hr : 2 < 2 * g + n)
    (hc : IsLocalRing.closedPoint R ∈ actualStableModelFieldLocus F) :
    HasFiniteGeometricAutomorphisms F := by
  let _ : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  obtain ⟨A, hA, t, _, ht, f, hf, he⟩ := exists_actualPrestableFiniteLine_after_localCover F
  have hu : Surjective t := by
    have h := (flat_and_surjective_SpecMap_iff (Spec.preimage t)).mpr ht
    rw [Spec.map_preimage] at h
    exact h.2
  obtain ⟨x, hx⟩ := t.surjective (IsLocalRing.closedPoint R)
  have ht0 : t (IsLocalRing.closedPoint A) = IsLocalRing.closedPoint R := by
    have h := (IsLocalRing.specializes_closedPoint x).map t.continuous
    rw [hx] at h
    exact ((IsLocalRing.specializes_closedPoint _).antisymm h).eq
  let G := cartesianPrestableFamily F t
  let k := IsLocalRing.ResidueField A
  let r := Spec.algebraMap A k
  have h0 : ClosedStable G := by
    intro L _ _ y
    apply (actualFibreFinite_cartesian_iff G r y).mpr
    apply (actualFibreFinite_cartesian_iff F t (y ≫ r)).mpr
    apply hc L
    have hv : r (IsLocalRing.closedPoint k) = IsLocalRing.closedPoint A :=
      IsLocalRing.comap_closedPoint (IsLocalRing.residue A)
    change t (r (y (IsLocalRing.closedPoint L))) = _
    rw [Subsingleton.elim (y (IsLocalRing.closedPoint L)) (IsLocalRing.closedPoint k), hv, ht0]
  let _ : Algebra ℂ A := ((Spec.preimage t).hom.comp (algebraMap ℂ R)).toAlgebra
  let _ : IsFinite f := hf
  have hG := stable_finite_line G h0 hr f he
  intro K _ _ y
  exact finite_image F t hG y (t.surjective _)

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog
