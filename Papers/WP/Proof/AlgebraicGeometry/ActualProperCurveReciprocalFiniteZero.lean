import Papers.WP.Proof.AlgebraicGeometry.ActualProperConnectedGroundConstants
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModulePullbackSections
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenResidueSectionLift
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenModuleRestriction

/-! Genuine reciprocal functions on a proper original curve cannot
have a pole with a finite coefficient that is everywhere a unit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.Geometry.GroundSections

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev rr {X : Scheme.{0}} {U V : X.Opens} (h : V ≤ U) := openCoefficientRestriction h

set_option maxHeartbeats 1250000 in
-- The global inverse glued on the original curve must be a ground constant.
/-- Actual original reciprocal coefficients on a proper connected
reduced curve have a zero on the regular chart whenever the inverse has
a zero on the other chart and the overlap is nonempty. -/
theorem actualProperCurve_reciprocalRegularCoefficient_hasZero
    {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsReduced X] [ConnectedSpace ↥X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] {P V : X.Opens} (hCover : P ⊔ V = ⊤)
    (a : Γ(X, P)) (b : Γ(X, V))
    (hInv : rr (inf_le_left : P ⊓ V ≤ P) a * rr (inf_le_right : P ⊓ V ≤ V) b = 1)
    (hOverlap : (P ⊓ V : Set X).Nonempty) {x : X} (hx : x ∈ V)
    (hxb : x ∉ X.basicOpen b) : ∃ y ∈ P, y ∉ X.basicOpen a := by
  by_contra h
  have hEq : X.basicOpen a = P := by
    apply le_antisymm (X.basicOpen_le a)
    intro y hy
    by_contra hy'
    exact h ⟨y, hy, hy'⟩
  let k : P ≤ X.basicOpen a := hEq.ge
  have hA := (X.toRingedSpace.isUnit_res_basicOpen a).map (rr k)
  change IsUnit (rr k (rr (X.basicOpen_le a) a)) at hA
  have hR : openCoefficientRestriction (X := X) (U := P) le_rfl =
      (rr k).comp (rr (X.basicOpen_le a)) :=
    openCoefficientRestriction_trans (X := X) (X.basicOpen_le a) k
  rw [openCoefficientRestriction_refl] at hR
  have hu : IsUnit a := by rwa [← RingHom.comp_apply, ← hR, RingHom.id_apply] at hA
  let ua := hu.unit
  let c : Γ(X, P) := (↑ua⁻¹ : Γ(X, P))
  have hac : a * c = 1 := by
    change a * ((↑ua⁻¹ : Γ(X, P))) = 1
    rw [← hu.unit_spec, Units.mul_inv]
  have hCompat : rr (inf_le_left : P ⊓ V ≤ P) c =
      rr (inf_le_right : P ⊓ V ≤ V) b := by
    apply (hu.map (rr (inf_le_left : P ⊓ V ≤ P))).mul_left_cancel
    rw [hInv, ← map_mul, hac, map_one]
  let M := SheafOfModules.unit X.ringCatSheaf
  let F := (affineGroundModuleSheafFunctor q).obj M
  let U : Bool → X.Opens
    | false => P
    | true => V
  have hU : iSup U = ⊤ := by simpa only [iSup_bool_eq, U, sup_comm] using hCover
  have hδ : actualTwoOpenDifference F U (c, b) = 0 := sub_eq_zero.mpr hCompat.symm
  obtain ⟨s, _, hs⟩ := exists_topSection_of_actualTwoOpenDifference_zero F U hU hδ
  change Γ(X, ⊤) at s
  change rr (le_top : V ≤ ⊤) s = b at hs
  obtain ⟨r, hr⟩ := (actualProperConnectedReduced_groundConstants_bijective q).surjective s
  rw [← hr] at hs
  by_cases hr0 : r = 0
  · rw [hr0, map_zero, map_zero] at hs
    rw [← hs, map_zero, mul_zero] at hInv
    let _ : Nonempty (P ⊓ V : X.Opens) := hOverlap.to_subtype
    exact zero_ne_one hInv
  · have hrUnit : IsUnit r := isUnit_iff_ne_zero.mpr hr0
    have hbUnit : IsUnit b := hs ▸ (hrUnit.map (constants q).hom).map (rr le_top)
    exact hxb ((X.basicOpen_of_isUnit hbUnit).symm ▸ hx)

end WP.AlgebraicGeometry.MarkedCurves
