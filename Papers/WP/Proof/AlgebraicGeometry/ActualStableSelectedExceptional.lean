import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOneExceptional
import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableGeometricFibreStructure
import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedChartTest

/-! Detection of the boundary missed by the open retaining all but one mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.SelectedChart

variable {T : Scheme.{0}} {g m : ℕ} (F : StableMarkedCurveFamily T g (m + 1))
    (k : Fin (m + 1)) {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (y : Spec (CommRingCat.of K) ⟶ T)

private abbrev X := (cartesianStableFamily F y).prestable.curve
private abbrev q := (cartesianStableFamily F y).prestable.projection

/-- The exceptional component occurs on the actual geometric fibre of the test family. -/
def ExceptionalAt : Prop :=
  let : IsReduced (X F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let : IsNoetherian (X F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let : IsProper (q F y) := (F.prestable.geometricFibres K y).proper
  ∃ n : ℕ, ∃ e : Fin (n + 1) ≃ IrreducibleComponent (X F y),
    ∃! j, ActualForgetOneExceptional (cartesianStableFamily F y) e k j

set_option maxHeartbeats 1750000 in
-- Identify the original pulled marking with deletion on the cartesian family.
/-- The pointwise failure of one-step selection is detected by a unique
trivalent rational component carrying the forgotten mark. -/
theorem not_at_iff_exceptional (hRange : 2 < 2 * g + m) :
    ¬ At k.succAboveEmb F y ↔ ExceptionalAt F k y := by
  let : IsReduced (X F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let : IsNoetherian (X F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let : ConnectedSpace (X F y) := actualPointedPrestableGeometricFibre_connectedSpace F.prestable y
  let T := F.prestable.geometricFibres K y
  let : IsProper (q F y) := T.proper
  let : Finite (MarkedFamilyIso (q F y) (q F y)
      (cartesianStableFamily F y).prestable.marks
      (cartesianStableFamily F y).prestable.marks) := F.stable K y
  have test {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (X F y)) :
      ¬ At k.succAboveEmb F y ↔
        ∃! j, ActualForgetOneExceptional (cartesianStableFamily F y) e k j :=
    actualForgetOne_not_finite_iff_existsUnique_exceptional (cartesianStableFamily F y)
      e k T.nodal T.dimension.le hRange T.genus
  constructor
  · intro h
    obtain ⟨n, ⟨e⟩⟩ := exists_actualPointedPrestableGeometricFibre_componentEnumeration
      F.prestable y
    exact ⟨n, e, (test e).mp h⟩
  · rintro ⟨n, e, he⟩
    exact (test e).mpr he

end WP.AlgebraicGeometry.MarkedCurves.SelectedChart
