import Papers.WP.Proof.AlgebraicGeometry.ActualStableNormalizedMarkedIdeal
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableMarkedSum

/-! The original marking divisor and the actual normalized conductor
multiply to the entire special divisor on the original component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable
open scoped BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog

private theorem comapProduct {X Y : Scheme.{0}} (f : X ⟶ Y) {J : Type}
    (s : Finset J) (I : J → Y.IdealSheafData) :
    (∏ j ∈ s, I j).comap f = ∏ j ∈ s, (I j).comap f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Scheme.IdealSheafData.comap_top _
  | insert j t hj h => simp [Finset.prod_insert hj, idealSheafComap_mul, h]

private theorem affineProduct {X : Scheme.{0}} (U : X.affineOpens) {J : Type}
    (s : Finset J) (I : J → X.IdealSheafData) :
    (∏ j ∈ s, I j).ideal U = ∏ j ∈ s, (I j).ideal U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj h => simp [Finset.prod_insert hj, h]

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {g m n : ℕ}
  (F : PointedPrestableFamily (Spec (CommRingCat.of K)) g m)
  [IsReduced F.curve] [IsNoetherian F.curve]
  (e : Fin (n + 1) ≃ IrreducibleComponent F.curve) (j : Fin (n + 1))

private abbrev q := F.projection
private abbrev s := F.marks
private abbrev v := Sigma.ι
  (fun k ↦ actualIntegralSchemeNormalization (actualReducedCurveComponent (e k))) j ≫
    actualReducedCurveComponentNormalizationMap e

private instance : IsProper (q F) := F.proper
private abbrev δ := actualNormalizedComponentSpecialDivisorι (q F) e (s F) j F.section_eq

set_option maxHeartbeats 1800000 in
-- Compare the genuine affine ideal sheaves using the exact ordered-mark and conductor product.
omit [IsAlgClosed K] in
/-- The actual finite special divisor has the product of the actual
normalized conductor and the original marked divisor pulled back to
this same original normalized component. -/
theorem normalizedSpecialDivisor_ideal_eq_conductor_mul_marking
    (hNodal : AtWorstNodal (q F)) :
    (δ F e j).ker = (actualNormalizedComponentConductorι (q F) e j).ker *
      (markingDivisorIdeal F).comap (v F e j) := by
  have hSmooth (k : Fin m) : SmoothAt (q F) (s F k (IsLocalRing.closedPoint K)) := by
    let C := F.smoothMarks k
    let _ : IsOpenImmersion C.j := C.open_j
    let _ : Smooth (C.j ≫ q F) := C.smooth
    have h := actualNodal_smoothOpen_smoothAt (q F) hNodal C.j
      (C.sectionLift (IsLocalRing.closedPoint K))
    change SmoothAt (q F) ((C.sectionLift ≫ C.j) (IsLocalRing.closedPoint K)) at h
    rw [C.factor] at h
    exact h
  apply Scheme.IdealSheafData.ext
  funext U
  rw [actualNormalizedComponentSpecialDivisor_ideal_eq_product (q F) e (s F) j
    F.section_eq hNodal hSmooth F.disjoint U]
  change _ = (actualNormalizedComponentConductorι (q F) e j).ker.ideal U *
    ((markingDivisorIdeal F).comap (v F e j)).ideal U
  unfold markingDivisorIdeal
  rw [comapProduct, affineProduct]

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog
