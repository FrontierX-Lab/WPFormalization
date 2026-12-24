import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndTransverse
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndHeight
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndShore
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.PeripheralBorel

/-! An actual transverse word and the full orbit formula at a positive cusp. -/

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

open WP.V5.Local.WPSource WP.V5.Local.BorderedWP
open WP.Geometry.HyperbolicMargulis WP.V5.Local.BasedCarrier

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)

include S in
theorem cusp_away (P : SL₂) (a : Deck R.val)
    (ha : π₀ (P * unipotent 1 * P⁻¹) = a) :
    ∃ (b : Deck R.val) (B : SL₂), π₀ B = b ∧ (P⁻¹ * B * P) 1 0 ≠ 0 := by
  obtain ⟨u,hu⟩ := Filling.positive_reference S
  let v : BorderedWP.MarkedRepresentation S 0 :=
    ⟨u.val,((actualZeroSliceIdentification S).admissible_iff u.val).mpr u.property⟩
  obtain ⟨b,_,hb,_⟩ := actual_marked_fricke_noncommuting_axial_pair v
  change IsAxial (u.val.hom b) at hb
  rw [hu] at hb
  let x : {h : PSL2 // IsAxial h} := ⟨b,hb⟩
  let B := positiveAxialSLLift x
  have hB : π₀ B = b := positiveAxialSLLift_project x
  let _ : DiscreteTopology (Deck R.val) := R.val.property.1
  exact ⟨b,B,hB,cusp_transverse (Deck R.val) P B (by rw [ha]; exact a.property)
    (by rw [hB]; exact b.property) (positiveAxialSLLift_trace x)⟩

theorem cusp_shift {a : Deck R.val} (P : SL₂)
    (ha : π₀ (P * unipotent 1 * P⁻¹) = a) (z : ℍ) :
    (a : PSL2) • (P • z) = P • ((1 : ℝ) +ᵥ z) := by
  rw [← ha]
  change (P * unipotent 1 * P⁻¹) • (P • z) = _
  rw [mul_smul,inv_smul_smul,mul_smul,unipotent_smul]

theorem cusp_power {a : Deck R.val} (P : SL₂)
    (ha : π₀ (P * unipotent 1 * P⁻¹) = a) (z : ℍ) (m : ℕ) :
    (a : PSL2) ^ m • (P • z) = P • ((m : ℝ) +ᵥ z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_smul, ih, cusp_shift P ha, ← add_vadd, add_comm, Nat.cast_succ]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
