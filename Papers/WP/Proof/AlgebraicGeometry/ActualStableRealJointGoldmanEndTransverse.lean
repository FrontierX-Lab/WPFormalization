import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndChart
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.CommonFixedLine
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualMarkedFrickeCompactLifts
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPeripheralPositive

/-! Every axial deck word moves the fixed point of an actual cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology Filter
open scoped UpperHalfPlane MatrixGroups unitInterval
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.MarkedReference
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.Topology.FreePuncturedWinding
local notation "SL₂" => SL(2, ℝ)

open WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Local.BorderedSource
local notation "π₀" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)
local notation "tr" A:max => Matrix.trace (Subtype.val (A : SL(2, ℝ)))

theorem cusp_transverse (Γ : Subgroup PSL2) [DiscreteTopology Γ]
    (P B : SL₂) (hu : π₀ (P * unipotent 1 * P⁻¹) ∈ Γ)
    (hb : π₀ B ∈ Γ) (ht : 2 < tr B) : (P⁻¹ * B * P) 1 0 ≠ 0 := by
  let D := P⁻¹ * B * P
  intro h
  have he : B * P = P * D := by simp [D, ← mul_assoc]
  have hl : B.val.mulVec (firstColumn P) = (D 0 0) • firstColumn P := by
    rw [← firstColumn_mul, he]
    ext i
    change (P * D) i 0 = D 0 0 * P i 0
    have hx : D 1 0 = 0 := h
    simp [Matrix.mul_apply,Fin.sum_univ_two,hx,mul_comm]
  have hc := commute_of_preserved_positive_line Γ (P * unipotent 1 * P⁻¹) B P
    hu hb ht.le (.inr ⟨1,one_ne_zero,rfl⟩) _ hl
  have hm : unipotent 1 * D = D * unipotent 1 := by
    have h₀ := congrArg (fun T : SL₂ => P⁻¹ * T * P) hc.eq
    simpa [D,mul_assoc] using h₀
  have hd := congrArg (fun U : SL₂ => U 0 1) hm
  have hd' : D 0 0 = D 1 1 := by
    simp [unipotent,Matrix.mul_apply,Fin.sum_univ_two] at hd
    linarith
  have htD : tr D = tr B := by
    rw [show D = P⁻¹ * B * (P⁻¹)⁻¹ by simp [D],Axial.trace_conjugate]
  have hx : D 1 0 = 0 := h
  have hp := D.property
  rw [Matrix.det_fin_two,hx,hd'] at hp
  rw [← htD,Matrix.trace_fin_two,hd'] at ht
  nlinarith

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
