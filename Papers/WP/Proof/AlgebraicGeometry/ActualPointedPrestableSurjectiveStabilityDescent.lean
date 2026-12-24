import Papers.WP.Proof.AlgebraicGeometry.ActualFlatMarkedGenericIsomorphismUniqueness
import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Geometric stability descends along an arbitrary surjective base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev FieldSpec (K : Type) [Field K] := Spec (CommRingCat.of K)

private abbrev GeometricAut {S : Scheme.{0}} {g n : ℕ} (F : PointedPrestableFamily S g n)
    {K : Type} [Field K] (y : FieldSpec K ⟶ S) :=
  MarkedFamilyIso (pullback.snd F.projection y) (pullback.snd F.projection y)
    (fibreMarks F y) (fibreMarks F y)

/-- A field-valued point of the original base lifts through any surjection
after extension to an algebraically closed field. -/
theorem exists_actualGeometricPoint_lift_after_field_extension {S T : Scheme.{0}}
    (u : T ⟶ S) [Surjective u] (K : Type) [Field K] (y : FieldSpec K ⟶ S) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (a : FieldSpec L ⟶ FieldSpec K)
      (z : FieldSpec L ⟶ T), z ≫ u = a ≫ y := by
  let W := pullback u y
  obtain ⟨x, _⟩ := (pullback.snd u y).surjective (IsLocalRing.closedPoint K)
  let k := W.residueField x
  let L := AlgebraicClosure k
  let v := Spec.algebraMap k L ≫ W.fromSpecResidueField x
  refine ⟨L, inferInstance, inferInstance, v ≫ pullback.snd u y, v ≫ pullback.fst u y, ?_⟩
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun t ↦ v ≫ t) pullback.condition).trans (Category.assoc _ _ _).symm)

/-- Finiteness of the actual marked automorphisms descends along a field
extension of the original test. All original ordered marks are retained. -/
theorem actualFibreMarkedAutomorphisms_finite_of_fieldExtension {S : Scheme.{0}} {g n : ℕ}
    (F : PointedPrestableFamily S g n) {K L : Type} [Field K] [Field L]
    (y : FieldSpec K ⟶ S) (a : FieldSpec L ⟶ FieldSpec K)
    (h : Finite (GeometricAut F (a ≫ y))) : Finite (GeometricAut F y) := by
  let : Algebra K L := (Spec.preimage a).hom.toAlgebra
  have ha : Spec.algebraMap K L = a := Spec.map_preimage a
  have hScalar : Finite (GeometricAut F (Spec.algebraMap K L ≫ y)) := ha.symm ▸ h
  let q := pullback.snd F.projection y
  let s := fibreMarks F y
  have hs (j : Fin n) : s j ≫ q = 𝟙 (FieldSpec K) :=
    cartesianMarks_snd F.projection y F.marks F.section_eq j
  let : Flat F.projection := F.flat
  let : IsProper F.projection := F.proper
  let : Flat q := inferInstanceAs (Flat (pullback.snd F.projection y))
  let : IsSeparated q := inferInstanceAs (IsSeparated (pullback.snd F.projection y))
  let e := iteratedCartesianMarkedIso F.projection y (Spec.algebraMap K L)
    F.marks F.section_eq
  exact @Finite.of_injective _ _ (e.automorphismEquiv.finite_iff.mpr hScalar) _
    (actualMarkedFamilyIso_cartesian_injective_of_injectiveAffineScalar q q s s hs hs
      (RingHom.injective (algebraMap K L)))

/-- If the actual Cartesian pullback is stable over a surjective base change,
the original family is geometrically stable on every original marked fibre. -/
theorem actualGeometricAutomorphisms_finite_descends_of_surjective {S T : Scheme.{0}}
    {g n : ℕ} (F : PointedPrestableFamily S g n) (u : T ⟶ S) [Surjective u]
    (hF : HasFiniteGeometricAutomorphisms (cartesianPrestableFamily F u)) :
    HasFiniteGeometricAutomorphisms F := by
  intro K _ _ y
  obtain ⟨L, hL, hAlg, a, z, hz⟩ := exists_actualGeometricPoint_lift_after_field_extension u K y
  let : Field L := hL
  let : IsAlgClosed L := hAlg
  let e := iteratedCartesianMarkedIso F.projection u z F.marks F.section_eq
  have hDirect : Finite (GeometricAut F (z ≫ u)) := e.automorphismEquiv.finite_iff.mp (hF L z)
  exact actualFibreMarkedAutomorphisms_finite_of_fieldExtension F y a (hz ▸ hDirect)

end WP.AlgebraicGeometry.MarkedCurves
