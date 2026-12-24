import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableNumericalStability

/-! Finiteness of represented geometric stabilizers of the original pointed curves. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}

/-- The points of a finite-type scheme over an algebraically closed field are
finite exactly when its structure morphism is finite. -/
theorem actualGeometricPoints_finite_iff_isFinite (q : X ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType q] [QuasiCompact q] :
    Finite {v : Spec (CommRingCat.of K) ⟶ X // v ≫ q = 𝟙 _} ↔ IsFinite q := by
  constructor
  · intro h
    let : Finite ↥(closedPoints X) :=
      Finite.of_injective _ (pointEquivClosedPoint q).symm.injective
    let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace q
    let : DiscreteTopology X := JacobsonSpace.discreteTopology (Set.toFinite _)
    let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace q
    let : Finite X := Set.finite_univ_iff.mp (isCompact_iff_finite.mp isCompact_univ)
    let : LocallyQuasiFinite q := locallyQuasiFinite_iff_finite_preimage_singleton.mpr
      fun x ↦ Set.toFinite (q ⁻¹' {x})
    exact IsFinite.of_locallyQuasiFinite q
  · intro h
    have hf := q.finite_preimage_singleton (IsLocalRing.closedPoint K)
    have hAll : (Set.univ : Set X).Finite :=
      hf.subset fun _ _ ↦ Subsingleton.elim _ _
    let : Finite X := Set.finite_univ_iff.mp hAll
    exact Finite.of_injective _ (pointEquivClosedPoint q).injective

/-- An isolated identity forces finiteness of a finite-type geometric stabilizer.
The translations need only reach the closed points of the geometric fibre. -/
theorem actualGeometricStabilizer_isFinite_iff_identity_isOpen
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q] [QuasiCompact q] (e : X)
    (translate : ∀ x ∈ closedPoints X, ∃ a : X ≅ X, a.hom e = x) :
    IsFinite q ↔ IsOpen ({e} : Set X) := by
  rw [← actualGeometricPoints_finite_iff_isFinite q]
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace q
  constructor
  · intro h
    let : Finite ↥(closedPoints X) :=
      Finite.of_injective _ (pointEquivClosedPoint q).symm.injective
    let : DiscreteTopology X := JacobsonSpace.discreteTopology (Set.toFinite _)
    exact isOpen_discrete _
  · intro h
    have hOpen (x : X) (hx : x ∈ closedPoints X) : IsOpen ({x} : Set X) := by
      obtain ⟨a, ha⟩ := translate x hx
      simpa only [Set.image_singleton, Scheme.Hom.homeomorph_apply, ha] using
        a.hom.homeomorph.isOpenMap _ h
    have hClosedPoints : IsOpen (closedPoints X) := by
      rw [← (closedPoints X).biUnion_of_singleton]
      exact isOpen_biUnion hOpen
    have hAll (x : X) : x ∈ closedPoints X := by
      by_contra hx
      obtain ⟨y, hy, hy'⟩ :=
        nonempty_inter_closedPoints ⟨x, hx⟩ hClosedPoints.isClosed_compl.isLocallyClosed
      exact hy hy'
    let : DiscreteTopology X := discreteTopology_iff_isOpen_singleton.mpr fun x ↦
      hOpen x (hAll x)
    let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace q
    let : Finite X := Set.finite_univ_iff.mp (isCompact_iff_finite.mp isCompact_univ)
    exact Finite.of_injective _ (pointEquivClosedPoint q).injective

/-- A geometric representative with the original automorphisms as its rational
points is finite on every geometric fibre precisely in the numerical stability range. -/
theorem actualPointedPrestable_numericallyStable_iff_finite_representedStabilizers
    {S : Scheme.{0}} {g n : ℕ} (r : S ⟶ Spec (CommRingCat.of ℚ))
    (F : PointedPrestableFamily S g n) (hRange : 2 < 2 * g + n)
    (T : ∀ (L : Type) [Field L] [IsAlgClosed L],
      (Spec (CommRingCat.of L) ⟶ S) → Over (Spec (CommRingCat.of L)))
    (hType : ∀ (L : Type) [Field L] [IsAlgClosed L] (y : Spec (CommRingCat.of L) ⟶ S),
      LocallyOfFiniteType (T L y).hom)
    (hCompact : ∀ (L : Type) [Field L] [IsAlgClosed L] (y : Spec (CommRingCat.of L) ⟶ S),
      QuasiCompact (T L y).hom)
    (E : ∀ (L : Type) [Field L] [IsAlgClosed L] (y : Spec (CommRingCat.of L) ⟶ S),
      {v : Spec (CommRingCat.of L) ⟶ (T L y).left // v ≫ (T L y).hom = 𝟙 _} ≃
        MarkedFamilyIso (pullback.snd F.projection y) (pullback.snd F.projection y)
          (fibreMarks F y) (fibreMarks F y)) :
    ActualPointedPrestableNumericallyStable r F ↔
      ∀ (L : Type) [Field L] [IsAlgClosed L] (y : Spec (CommRingCat.of L) ⟶ S),
        IsFinite (T L y).hom := by
  rw [← actualPointedPrestable_finiteGeometricAutomorphisms_iff_numerical r F hRange]
  unfold HasFiniteGeometricAutomorphisms
  constructor
  · intro h L hL hAlg y
    let : LocallyOfFiniteType (T L y).hom := hType L y
    let : QuasiCompact (T L y).hom := hCompact L y
    let : Finite _ := h L y
    exact (actualGeometricPoints_finite_iff_isFinite (T L y).hom).mp
      (Finite.of_injective _ (E L y).injective)
  · intro h L hL hAlg y
    let : LocallyOfFiniteType (T L y).hom := hType L y
    let : QuasiCompact (T L y).hom := hCompact L y
    let : Finite _ := (actualGeometricPoints_finite_iff_isFinite (T L y).hom).mpr (h L y)
    exact Finite.of_injective _ (E L y).symm.injective

end WP.AlgebraicGeometry.MarkedCurves
