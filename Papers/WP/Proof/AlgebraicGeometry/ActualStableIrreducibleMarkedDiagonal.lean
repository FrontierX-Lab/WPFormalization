import Papers.WP.Proof.AlgebraicGeometry.ActualIrreducibleSelectedMarkStability
import Papers.WP.Proof.AlgebraicGeometry.ActualStableTrinionEtaleAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointRepresentableDiagonal

/-! Proper diagonal for arbitrarily many marks on irreducible genus-zero and
genus-one curves, with no constancy or reducedness assumption on the base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {S : Scheme.{0}} {g m : ℕ} (p : S ⟶ ground)

/-- Irreducibility is tested on the original geometric fibres. -/
def ActualMarkedIrreducibleFibres (F : StableMarkedCurveFamily S g m) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S),
    IrreducibleSpace ↥(pullback F.prestable.projection y)

include p in
/-- Every selection of three marks stays stable on geometrically irreducible fibres. -/
theorem actualSelectedThreeStable (i : Fin 3 ↪ Fin m) (F : StableMarkedCurveFamily S g m)
    (hF : ActualMarkedIrreducibleFibres F) :
    HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks i F) := by
  intro K hK hAlg y
  let A := actualPrestableSelectedMarks i F
  let : CharZero K := actualPointedPrestableGeometricFibre_charZero y (p ≫ Spec.algebraMap ℚ ℂ)
  let : IsReduced (pullback A.projection y) := actualPointedPrestableGeometricFibre_isReduced A y
  let : IsNoetherian (pullback A.projection y) :=
    actualPointedPrestableGeometricFibre_isNoetherian A y
  let : IrreducibleSpace ↥(pullback A.projection y) := hF K y
  let T := A.geometricFibres K y
  let : IsProper (pullback.snd A.projection y) := T.proper
  apply finite_actualIrreducibleThreeMarkedAutomorphisms (pullback.snd A.projection y)
    T.nodal T.dimension.le (fibreMarks A y) (actualPointedPrestableGeometricFibre_section A y)
  intro a b h
  by_contra hn
  let B := cartesianPrestableFamily A y
  let x := IsLocalRing.closedPoint K
  have hab : B.marks a = B.marks b := h
  exact (Set.disjoint_left.mp (B.disjoint hn)) (a := B.marks a x)
    (Set.mem_range_self _) ⟨x, by rw [hab]⟩

include p in
/-- In positive genus a single original smooth mark suffices, even on nodal fibres. -/
theorem actualSelectedOneStable (i : Fin 1 ↪ Fin m) (F : StableMarkedCurveFamily S g m)
    (hg : 0 < g) (hF : ActualMarkedIrreducibleFibres F) :
    HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks i F) := by
  intro K hK hAlg y
  let A := actualPrestableSelectedMarks i F
  let : CharZero K := actualPointedPrestableGeometricFibre_charZero y (p ≫ Spec.algebraMap ℚ ℂ)
  let : IsReduced (pullback A.projection y) := actualPointedPrestableGeometricFibre_isReduced A y
  let : IsNoetherian (pullback A.projection y) :=
    actualPointedPrestableGeometricFibre_isNoetherian A y
  let : IrreducibleSpace ↥(pullback A.projection y) := hF K y
  let T := A.geometricFibres K y
  let : IsProper (pullback.snd A.projection y) := T.proper
  apply finite_actualIrreducibleOneMarkedAutomorphisms (pullback.snd A.projection y)
    T.nodal T.dimension.le (fibreMarks A y) (actualPointedPrestableGeometricFibre_section A y)
  · exact actualStableMark_smoothAt_overField (cartesianStableFamily F y) (i 0)
      (IsLocalRing.closedPoint K)
  · exact lt_of_lt_of_eq hg T.genus.symm

include p in
/-- The full diagonal in genus zero is a closed immersion on the irreducible locus. -/
theorem exists_actualStableGenusZeroIrreducibleDiagonal (hm : 3 ≤ m)
    (F G : StableMarkedCurveFamily S 0 m)
    (hF : ActualMarkedIrreducibleFibres F) (hG : ActualMarkedIrreducibleFibres G) :
    ∃ Y : Over S, Nonempty ((actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy Y) ∧
      IsClosedImmersion Y.hom ∧ IsProper Y.hom ∧ IsFinite Y.hom ∧ FormallyUnramified Y.hom := by
  let i : Fin 3 ↪ Fin m := Fin.castLEEmb hm
  let h := actualSelectedThreeStable p i F hF
  let k := actualSelectedThreeStable p i G hG
  let e := actualStableTrinionDiagonal p (actualStableSelectedMarks i F h)
    (actualStableSelectedMarks i G k)
  obtain ⟨Y, j, E, hj, _⟩ := exists_actualStableSelectedMarksDiagonal i F G h k e
  have he : j.left = Y.hom := (Category.comp_id _).symm.trans (Over.w j)
  let : IsClosedImmersion Y.hom := he ▸ hj
  exact ⟨Y, ⟨E⟩, inferInstance, inferInstance, inferInstance, inferInstance⟩

include p in
/-- The full diagonal in genus one is proper and finite on the irreducible locus. -/
theorem exists_actualStableGenusOneIrreducibleDiagonal (hm : 1 ≤ m)
    (F G : StableMarkedCurveFamily S 1 m)
    (hF : ActualMarkedIrreducibleFibres F) (hG : ActualMarkedIrreducibleFibres G) :
    ∃ Y : Over S, Nonempty ((actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy Y) ∧
      IsProper Y.hom ∧ IsFinite Y.hom ∧ FormallyUnramified Y.hom := by
  let i : Fin 1 ↪ Fin m := Fin.castLEEmb hm
  let h := actualSelectedOneStable p i F (by decide) hF
  let k := actualSelectedOneStable p i G (by decide) hG
  obtain ⟨Y, ⟨e⟩, hy, hu⟩ := exists_actualStableOnePoint_finite_formallyUnramified_fppfDiagonal
    (actualStableSelectedMarks i F h) (actualStableSelectedMarks i G k) p
  exact exists_actualStableFiniteDiagonal_of_selectedMarks i F G h k e

end WP.AlgebraicGeometry.MarkedCurves
