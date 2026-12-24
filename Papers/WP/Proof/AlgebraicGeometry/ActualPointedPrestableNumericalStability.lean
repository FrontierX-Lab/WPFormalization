import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableGeometricFibreStructure
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNumericalStabilityEquivalence

/-! The original prestable family is stable exactly by numerical stability on its own fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} {g n : ℕ} (r : S ⟶ Spec (CommRingCat.of ℚ))
    (F : PointedPrestableFamily S g n)

/-- Numerical stability on the original algebraically closed geometric
fibres of the same prestable curve and original marks. -/
def ActualPointedPrestableNumericallyStable : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S),
    let : CharZero K := actualPointedPrestableGeometricFibre_charZero y r
    let : IsReduced (pullback F.projection y) := actualPointedPrestableGeometricFibre_isReduced F y
    let : IsNoetherian (pullback F.projection y) :=
      actualPointedPrestableGeometricFibre_isNoetherian F y
    let : IsProper (pullback.snd F.projection y) := (F.geometricFibres K y).proper
    ∃ d : ℕ, ∃ e : Fin (d + 1) ≃ IrreducibleComponent (pullback F.projection y),
      ActualNodalMarkedNumericalStability (pullback.snd F.projection y) e (fibreMarks F y)

set_option maxHeartbeats 1500000 in
-- Both implications use the original geometric fibre fields and the same ordered sections.
/-- In the original stable range, the finite-automorphism field and the
genuine normalized numerical condition are equivalent on the original family. -/
theorem actualPointedPrestable_finiteGeometricAutomorphisms_iff_numerical
    (hRange : 2 < 2 * g + n) :
    HasFiniteGeometricAutomorphisms F ↔ ActualPointedPrestableNumericallyStable r F := by
  constructor
  · intro hStable K hK hAlg y
    let : CharZero K := actualPointedPrestableGeometricFibre_charZero y r
    let : IsReduced (pullback F.projection y) := actualPointedPrestableGeometricFibre_isReduced F y
    let : IsNoetherian (pullback F.projection y) :=
      actualPointedPrestableGeometricFibre_isNoetherian F y
    let X : Scheme.{0} := pullback F.projection y
    let : ConnectedSpace X := actualPointedPrestableGeometricFibre_connectedSpace F y
    let T := F.geometricFibres K y
    let : IsProper (pullback.snd F.projection y) := T.proper
    obtain ⟨d, ⟨e⟩⟩ := exists_actualPointedPrestableGeometricFibre_componentEnumeration F y
    exact ⟨d, e, (actualNodalMarkedFiniteAutomorphisms_iff_numerical
      (pullback.snd F.projection y) e (fibreMarks F y)
      (actualPointedPrestableGeometricFibre_section F y) T.nodal T.dimension.le
      hRange T.genus).mp (hStable K y)⟩
  · intro hNumeric K hK hAlg y
    let : CharZero K := actualPointedPrestableGeometricFibre_charZero y r
    let : IsReduced (pullback F.projection y) := actualPointedPrestableGeometricFibre_isReduced F y
    let : IsNoetherian (pullback F.projection y) :=
      actualPointedPrestableGeometricFibre_isNoetherian F y
    let T := F.geometricFibres K y
    let : IsProper (pullback.snd F.projection y) := T.proper
    obtain ⟨d, e, h⟩ := hNumeric K y
    exact finite_actualNumericallyStableNodalMarkedAutomorphisms (pullback.snd F.projection y)
      e (fibreMarks F y) (actualPointedPrestableGeometricFibre_section F y)
      T.nodal T.dimension.le h

/-- An original stable family has the numerical property on its own
curves, conductor branches, marking and geometric loci. -/
theorem actualStableMarkedCurveFamily_numericallyStable
    (hRange : 2 < 2 * g + n) (G : StableMarkedCurveFamily S g n) :
    ActualPointedPrestableNumericallyStable r G.prestable :=
  (actualPointedPrestable_finiteGeometricAutomorphisms_iff_numerical r G.prestable hRange).mp
    G.stable

/-- The numerical stability condition constructs the original finite-automorphism
field without changing the underlying original prestable family. -/
def actualStableMarkedCurveFamily_of_numericalStability
    (hRange : 2 < 2 * g + n) (h : ActualPointedPrestableNumericallyStable r F) :
    StableMarkedCurveFamily S g n :=
  ⟨F, (actualPointedPrestable_finiteGeometricAutomorphisms_iff_numerical r F hRange).mpr h⟩

end WP.AlgebraicGeometry.MarkedCurves
