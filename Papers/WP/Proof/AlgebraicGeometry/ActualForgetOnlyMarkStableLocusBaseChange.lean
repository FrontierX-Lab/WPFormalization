import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkStableLocus
import Papers.WP.Proof.AlgebraicGeometry.ActualFlatMarkedGenericIsomorphismUniqueness
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Fieldwise unmarked stability descends along the actual change of geometric point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} {g n : ℕ}

private abbrev Z (K : Type) [CommRing K] := Spec (CommRingCat.of K)

private abbrev FibreAut (F : PointedPrestableFamily S g n) {K : Type} [Field K]
    (y : Z K ⟶ S) :=
  MarkedFamilyIso (pullback.snd F.projection y) (pullback.snd F.projection y)
    (fibreMarks F y) (fibreMarks F y)

private theorem finite_fibreAut_of_fieldExtension (F : PointedPrestableFamily S g n)
    {K E : Type} [Field K] [Field E] (y : Z K ⟶ S) (r : Z E ⟶ Z K)
    (h : Finite (FibreAut F (r ≫ y))) : Finite (FibreAut F y) := by
  let : Algebra K E := (Spec.preimage r).hom.toAlgebra
  have hr : Spec.algebraMap K E = r := Spec.map_preimage r
  have he : Finite (FibreAut F (Spec.algebraMap K E ≫ y)) := hr.symm ▸ h
  let q := pullback.snd F.projection y
  let t := fibreMarks F y
  have ht (i : Fin n) : t i ≫ q = 𝟙 (Z K) :=
    cartesianMarks_snd F.projection y F.marks F.section_eq i
  let : Flat F.projection := F.flat
  let : IsProper F.projection := F.proper
  let : Flat q := inferInstanceAs (Flat (pullback.snd F.projection y))
  let : IsSeparated q := inferInstanceAs (IsSeparated (pullback.snd F.projection y))
  let D := iteratedCartesianMarkedIso F.projection y (Spec.algebraMap K E)
    F.marks F.section_eq
  let : Finite (MarkedFamilyIso
      (pullback.snd q (Spec.algebraMap K E)) (pullback.snd q (Spec.algebraMap K E))
      (cartesianMarks q (Spec.algebraMap K E) t ht)
      (cartesianMarks q (Spec.algebraMap K E) t ht)) :=
    D.automorphismEquiv.finite_iff.mpr he
  exact Finite.of_injective _
    (actualMarkedFamilyIso_cartesian_injective_of_injectiveAffineScalar q q t t ht ht
      (RingHom.injective (algebraMap K E)))

private abbrev forget (F : StableMarkedCurveFamily S g 1) :=
  actualPointedPrestableForgetLast (n := 0) F.prestable

/-- The original unmarked-stability condition descends from a point of any actual base change. -/
theorem actualForgetOnlyMarkStableLocus_mem_of_cartesian
    (F : StableMarkedCurveFamily S g 1) {T : Scheme.{0}} (a : T ⟶ S) (t : T)
    (ht : t ∈ actualForgetOnlyMarkStableLocus (cartesianStableFamily F a)) :
    a t ∈ actualForgetOnlyMarkStableLocus F := by
  intro K _ _ y hy
  obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback a y) t (IsLocalRing.closedPoint K) hy.symm
  let W := pullback a y
  let L := W.residueField w
  let E := AlgebraicClosure L
  let u : Z E ⟶ W := Spec.algebraMap L E ≫ W.fromSpecResidueField w
  let l := u ≫ pullback.fst a y
  let r := u ≫ pullback.snd a y
  have hu : u (IsLocalRing.closedPoint E) = w :=
    W.fromSpecResidueField_apply w (Spec.algebraMap L E (IsLocalRing.closedPoint E))
  have hl : l (IsLocalRing.closedPoint E) = t := (congrArg (pullback.fst a y) hu).trans hw
  have hs : l ≫ a = r ≫ y := by
    calc
      l ≫ a = u ≫ (pullback.fst a y ≫ a) := Category.assoc _ _ _
      _ = u ≫ (pullback.snd a y ≫ y) := congrArg (u ≫ ·) pullback.condition
      _ = r ≫ y := (Category.assoc _ _ _).symm
  let D := iteratedCartesianMarkedIso (forget F).projection a l
    (forget F).marks (forget F).section_eq
  have hd := ht E l hl
  have he : Finite (FibreAut (forget F) (l ≫ a)) := D.automorphismEquiv.finite_iff.mp hd
  have hE : Finite (FibreAut (forget F) (r ≫ y)) := hs ▸ he
  exact finite_fibreAut_of_fieldExtension (forget F) y r hE

/-- The original unmarked-stability locus commutes with every actual Cartesian base change. -/
theorem actualForgetOnlyMarkStableLocus_cartesian (F : StableMarkedCurveFamily S g 1)
    {T : Scheme.{0}} (a : T ⟶ S) :
    actualForgetOnlyMarkStableLocus (cartesianStableFamily F a) =
      a ⁻¹' actualForgetOnlyMarkStableLocus F := by
  ext t
  exact ⟨actualForgetOnlyMarkStableLocus_mem_of_cartesian F a t,
    actualForgetOnlyMarkStableLocus_mem_cartesian F a t⟩

/-- A Cartesian family has stable unmarked underlying curves exactly when its actual base
map factors setwise through the original unmarked-stability locus. -/
theorem actualForgetOnlyMark_geometricAutomorphisms_iff_range
    (F : StableMarkedCurveFamily S g 1) {T : Scheme.{0}} (a : T ⟶ S) :
    HasFiniteGeometricAutomorphisms
        (forget (cartesianStableFamily F a)) ↔
      Set.range a ⊆ actualForgetOnlyMarkStableLocus F := by
  constructor
  · intro h _ hz
    obtain ⟨t, rfl⟩ := hz
    apply actualForgetOnlyMarkStableLocus_mem_of_cartesian F a t
    intro K _ _ y _
    exact h K y
  · intro h
    exact (actualForgetOnlyMarkStableFamily_of_range F a h).stable

end WP.AlgebraicGeometry.MarkedCurves
