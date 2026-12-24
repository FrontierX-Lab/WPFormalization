import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafMarkedTwistSlope
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafTwistInversion

/-! The signed inverse trace has unit derivative along the genuine marked
Fenchel–Nielsen twist in either allowed orientation of the original cut. -/

noncomputable section
set_option autoImplicit false

open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common WP.V5.Brownian.BC.Geometry OpeningHead
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar (diagonal_val)

local notation "q" => (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) : SL(2, ℝ) →* PSL2)

set_option maxHeartbeats 650000 in
-- The dependent original root and child folds are read in a common cubic frame.
/-- At the original surface the PSL crossing-word readout agrees with the
literal shifted trace in the angle-cell formula. -/
theorem actual_bc_two_leaf_physical_crossing_trace_base (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (D : DevelopingAtlas (.inl (actualBCTwoLeafTree p))) :
    let t := actualBCTwoLeafTree p
    let vR := addressVertex (.inl t) [true] (by rfl)
    bcPhysicalShiftedTrace (foldGenerator D (rootVertex (.inl t)) * foldGenerator D vR) =
      (bcTwoLeafTracePair (bcAngleLogLambdaRatios p)).2 := by
  intro t vR
  let v := addressVertex (.inl t) [] (by rfl)
  let u := foldGenerator D (rootVertex (.inl t))
  let w := foldGenerator D vR
  let x := vertexLambdas (.inl t) v 1
  let y := vertexLambdas (.inl t) v 2
  let B := bcChildFoldSL 2 (-Real.log x)
  let C := bcChildFoldSL 0 (Real.log (x/y))
  let z := bcTwoLeafTracePair (bcAngleLogLambdaRatios p)
  obtain ⟨_,P,_,hBase,_⟩ := actual_bc_two_leaf_length_crossing_trace_physical p hp D
  have hZero : diagonal 0 = 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [diagonal_val]
  have hId : P * diagonal 0 * P⁻¹ = 1 := by rw [hZero,mul_one,mul_inv_cancel]
  change 2 - Matrix.trace (C * (P * diagonal 0 * P⁻¹) * B *
      (P * diagonal 0 * P⁻¹)⁻¹).val = z.2 at hBase
  rw [hId,mul_one,inv_one,mul_one] at hBase
  have hgt : 4 < z.2 := by
    let X := Real.exp (bcAngleLogLambdaRatios p).1
    let Y := Real.exp (bcAngleLogLambdaRatios p).2
    have hx : 0 < X := Real.exp_pos _
    have hy : 0 < Y := Real.exp_pos _
    change 4 < (X+Y+1)^2/Y
    apply (lt_div_iff₀ hy).mpr
    nlinarith only [sq_nonneg (Y-1),sq_nonneg X,mul_pos hx hy,hx]
  obtain ⟨hC,_,hB⟩ := actual_bc_two_leaf_fold_matrices p hp D
  change q C = (D.chart v)⁻¹ * u * D.chart v at hC
  change q B = (D.chart v)⁻¹ * w * D.chart v at hB
  have he : q (C*B) = (D.chart v)⁻¹ * (u*w) * D.chart v := by
    rw [map_mul,hC,hB]
    group
  have hShift : bcPhysicalShiftedTrace (q (C*B)) = bcPhysicalShiftedTrace (u*w) := by
    rw [he]
    simpa only [inv_inv] using bc_physical_shifted_trace_conjugate (u*w) (D.chart v)⁻¹
  change bcPhysicalShiftedTrace (u*w) = z.2
  rw [←hShift,bc_physical_shifted_trace_eq_of_negative_trace _ (by linarith)]
  exact hBase

set_option maxHeartbeats 750000 in
-- The chart family depends on the original native marked group and labelled cusps.
set_option backward.isDefEq.respectTransparency false in
/-- On the actual marked physical twist curve through the original
two-leaf quotient, the signed inverse trace starts at the original angle
value and differentiates as that same twist, up to the cut orientation. -/
theorem exists_actual_bc_two_leaf_marked_twist_calibration (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (R : FiniteRealization (actualBCTwoLeafTree p)) :
    let t := actualBCTwoLeafTree p
    let D := R.geometry.atlas
    let H := R.geometry.holonomy
    let T := actualBCTwoLeafCofinite p R
    let P : PeripheralSystem T.val 4 := R.cusps.peripheral
    let i : Fin (pantsDimension 0 4) := ⟨0,by decide⟩
    let r : OpeningFoldIndex t := ⟨addressVertex (.inl t) [true] (by rfl),by rfl⟩
    let o : OpeningFoldIndex t := ⟨rootVertex (.inl t),by rfl⟩
    let w := actualFiniteLeafDeck D H o * actualFiniteLeafDeck D H r
    let z := bcTwoLeafTracePair (bcAngleLogLambdaRatios p)
    ∃ E : ReferencePants T P 0, ∃ η : ℝ, (η = 1 ∨ η = -1) ∧
      ∀ F : ClassicalFNCoordinates E,
        let ξ := F.chart (toMarkedClass (bcOriginalIdentityMarked P))
        let τ (s : ℝ) := -Real.arcosh (bcTwistTraceScale z.1 *
          bcMarkedPhysicalShiftedTrace P w (F.chart.symm (borderedFNTwistCoordinate i ξ s)) - 1)
        τ 0 = (bcTwoLeafLengthTwist p).2 ∧ HasDerivAt τ η 0 := by
  intro t D H T P i r o w z
  obtain ⟨E,ε,hε,hSlope⟩ := exists_actual_bc_two_leaf_marked_twist_slope p hp R
  refine ⟨E,-ε,?_,?_⟩
  · rcases hε with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)
  intro F ξ τ
  let f (s : ℝ) :=
    bcMarkedPhysicalShiftedTrace P w (F.chart.symm (borderedFNTwistCoordinate i ξ s))
  have hCoord : borderedFNTwistCoordinate i ξ 0 = ξ := by
    apply Subtype.ext
    change (ξ.val.1, fun j => ξ.val.2 j + if j = i then (0 : ℝ) else 0) = ξ.val
    simp
  have hBase : f 0 = z.2 := by
    unfold f
    rw [hCoord]
    change bcMarkedPhysicalShiftedTrace P w
      (F.chart.symm (F.chart (toMarkedClass (bcOriginalIdentityMarked P)))) = _
    rw [F.chart.symm_apply_apply]
    exact actual_bc_two_leaf_physical_crossing_trace_base p hp D
  constructor
  · change -Real.arcosh (bcTwistTraceScale z.1 * f 0 - 1) =
      -Real.arcosh (bcTwistTraceArgument z)
    rw [hBase]
    rfl
  · have hInv := actual_bc_two_leaf_twist_inverse_hasDerivAt p hp
    change HasDerivAt (fun Y => -Real.arcosh (bcTwistTraceScale z.1 * Y - 1)) _ z.2 at hInv
    rw [←hBase] at hInv
    have h := hInv.comp (0 : ℝ) (hSlope F)
    convert h using 1
    · rfl
    · have hs := (actual_bc_two_leaf_axial_trace_speed_pos p hp).ne'
      field_simp [hs]

end WP.V5.Brownian.BC.FiniteForestGeometry
