import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafCommonMarkedContinuity

/-! One single actual marked Fenchel–Nielsen chart calibrates the signed
inverse trace on all original two-leaf points with one orientation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common OpeningHead WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreMarking WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar

private theorem bc_axis_translation_neg (P : SL(2, ℝ)) (t : ℝ) :
    physicalAxisTranslation P (-t) = (physicalAxisTranslation P t)⁻¹ := by
  let q : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))
  change q (P * diagonal (-t) * P⁻¹) = (q (P * diagonal t * P⁻¹))⁻¹
  rw [←diagonal_inv,←map_inv]
  congr 1
  group

set_option maxHeartbeats 1600000 in
-- One reference cut tracks the two original based words throughout the varying family.
/-- All two-leaf points have their literal original length and inverse
trace in one actual marked chart. The inverse trace differentiates with
constant sign and unit speed on that chart's physical twist fibres. -/
theorem exists_actual_bc_two_leaf_common_twist_calibration
    (hClassical : ClassicalOrientedFiniteEndsMarking)
    (p : ℝ × ℝ) (hp : p ∈ actualBCTwoLeafOpenCell)
    (R : FiniteRealization (actualBCTwoLeafTree p)) :
    let T := actualBCTwoLeafCofinite p R
    let P : PeripheralSystem T.val 4 := R.cusps.peripheral
    let i : Fin (pantsDimension 0 4) := ⟨0,by decide⟩
    let a := bcTwoLeafBasedFold p R 1 * bcTwoLeafBasedFold p R 2
    let w := bcTwoLeafBasedFold p R 0 * bcTwoLeafBasedFold p R 2
    ∃ E : ReferencePants T P 0, ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ (E.axis i).deck = a ∧
      ∀ (F : ClassicalFNCoordinates E) (q : ℝ × ℝ) (hq : q ∈ actualBCTwoLeafOpenCell)
        (S : FiniteRealization (actualBCTwoLeafTree q)),
        let ξ := F.chart (toMarkedClass (bcTwoLeafVaryingMarked hClassical p q hp hq R S))
        let X := 2 + 2 * Real.cosh (ξ.val.1 i / 2)
        let τ (s : ℝ) := -Real.arcosh (bcTwistTraceScale X *
          bcMarkedPhysicalShiftedTrace P w (F.chart.symm (borderedFNTwistCoordinate i ξ s)) - 1)
        (ξ.val.1 i,τ 0) = bcTwoLeafLengthTwist q ∧ HasDerivAt τ η 0 := by
  intro T P i a w
  obtain ⟨E,hDeck,hSep,hSides⟩ := exists_actual_bc_two_leaf_original_cut_sides p hp R
  let u := bcTwoLeafBasedFold p R 0
  let v := bcTwoLeafBasedFold p R 2
  let left := (E.sides i).left
  let right := (E.sides i).right
  have hSides' :
      (u ∈ FN.componentStabilizer (E.axis i) left ∧
        v ∈ FN.componentStabilizer (E.axis i) right) ∨
      (u ∈ FN.componentStabilizer (E.axis i) right ∧
        v ∈ FN.componentStabilizer (E.axis i) left) := by
    rcases hSides with h | h
    · exact Or.inr ⟨h.2.2,h.2.1⟩
    · exact Or.inl ⟨h.2.2,h.2.1⟩
  have hDir : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ (ρ σ : Representation T) (A : SL(2, ℝ)) (s : ℝ),
        SeparatingTwistRelation (E.sides i) ρ σ A s →
        bcPhysicalShiftedTrace (σ.hom w) =
          bcPhysicalShiftedTrace (ρ.hom u * physicalAxisTranslation A (ε*s) *
            ρ.hom v * (physicalAxisTranslation A (ε*s))⁻¹) := by
    rcases hSides' with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · refine ⟨1,Or.inl rfl,fun ρ σ A s h => ?_⟩
      change bcPhysicalShiftedTrace (σ.hom (u*v)) = _
      rw [map_mul,h.2.1 ⟨u,hu⟩,h.2.2 ⟨v,hv⟩,one_mul]
      congr 1
      group
      rfl
    · refine ⟨-1,Or.inr rfl,fun ρ σ A s h => ?_⟩
      change bcPhysicalShiftedTrace (σ.hom (u*v)) = _
      rw [map_mul,h.2.2 ⟨u,hu⟩,h.2.1 ⟨v,hv⟩,neg_one_mul,bc_axis_translation_neg,inv_inv]
      let Q := physicalAxisTranslation A s
      have hConj : (Q*ρ.hom u*Q⁻¹) * ρ.hom v =
          Q*(ρ.hom u*Q⁻¹*ρ.hom v*Q)*Q⁻¹ := by group
      change bcPhysicalShiftedTrace ((Q*ρ.hom u*Q⁻¹)*ρ.hom v) = _
      rw [hConj,bc_physical_shifted_trace_conjugate]
  obtain ⟨ε,hε,hDir⟩ := hDir
  refine ⟨E,ε,hε,hDeck,?_⟩
  intro F q hq S ξ X τ
  let ρ := bcTwoLeafVaryingMarked hClassical p q hp hq R S
  let D := S.geometry.atlas
  let t := actualBCTwoLeafTree q
  let vL := addressVertex (.inl t) [false] (by rfl)
  let vR := addressVertex (.inl t) [true] (by rfl)
  let g := foldGenerator D vL * foldGenerator D vR
  let z := bcTwoLeafTracePair (bcAngleLogLambdaRatios q)
  have hRead (j : Fin 3) : ρ.val.hom (bcTwoLeafBasedFold p R j) =
      (bcTwoLeafBasedFold q S j : PSL2) :=
    congrArg Subtype.val (bc_two_leaf_deck_change_fold p q R S j)
  have hU : ρ.val.hom u = foldGenerator D (rootVertex (.inl t)) := hRead 0
  have hV : ρ.val.hom v = foldGenerator D vR := hRead 2
  have hA : ρ.val.hom (E.axis i).deck = g := by
    change (E.axis i).deck = a at hDeck
    rw [hDeck]
    change ρ.val.hom (bcTwoLeafBasedFold p R 1 * bcTwoLeafBasedFold p R 2) = _
    rw [map_mul,hRead,hRead]
    rfl
  have hL : ξ.val.1 i = (bcTwoLeafLengthTwist q).1 := by
    change (F.chart (toMarkedClass ρ)).val.1 i = _
    rw [F.actualLength,hA]
    exact (actual_bc_two_leaf_length_crossing_trace_physical q hq D).1.symm
  have hX : X = z.1 := by
    change 2 + 2 * Real.cosh (ξ.val.1 i / 2) = _
    rw [hL]
    change 2 + 2 * Real.cosh ((2 * Real.arcosh ((z.1 - 2) / 2)) / 2) = _
    rw [show (2 * Real.arcosh ((z.1 - 2) / 2)) / 2 = Real.arcosh ((z.1 - 2) / 2) by ring]
    have h := bc_two_leaf_trace_pair_first_gt_four (bcAngleLogLambdaRatios q)
    change 4 < z.1 at h
    rw [Real.cosh_arcosh (by linarith)]
    ring
  let f (s : ℝ) := bcMarkedPhysicalShiftedTrace P w
    (F.chart.symm (borderedFNTwistCoordinate i ξ s))
  have hCoord : borderedFNTwistCoordinate i ξ 0 = ξ := by
    apply Subtype.ext
    change (ξ.val.1,fun j => ξ.val.2 j + if j = i then (0 : ℝ) else 0) = ξ.val
    simp
  have hBase : f 0 = z.2 := by
    unfold f
    rw [hCoord]
    change bcMarkedPhysicalShiftedTrace P w (F.chart.symm (F.chart (toMarkedClass ρ))) = _
    rw [F.chart.symm_apply_apply]
    exact congrArg Prod.snd (actual_bc_two_leaf_common_marked_trace_pair hClassical p q hp hq R S)
  have hτ : τ 0 = (bcTwoLeafLengthTwist q).2 := by
    change -Real.arcosh (bcTwistTraceScale X * f 0 - 1) = -Real.arcosh (bcTwistTraceArgument z)
    rw [hX,hBase]
    rfl
  refine ⟨Prod.ext hL hτ,?_⟩
  obtain ⟨A,hNorm,hSpeed⟩ := actual_bc_two_leaf_global_physical_crossing_trace_speed q hq D
  have hN : NormalizesImageAxis ρ.val (E.axis i).deck A := by
    unfold NormalizesImageAxis
    rw [hA]
    exact ⟨(actual_bc_two_leaf_child_pair_physicalLength q hq D).2,hNorm.symm⟩
  let σ (s : ℝ) := (F.physicalTwists ρ i s).choose
  have hT (s : ℝ) : PhysicalTwistRelation E i ρ (σ s) s :=
    (F.physicalTwists ρ i s).choose_spec.1
  have hSame (s : ℝ) : SeparatingTwistRelation (E.sides i) ρ.val (σ s).val A s := by
    obtain ⟨B,hB | ⟨N,_,_⟩⟩ := hT s
    · have h := hB.2
      have hFrame := actual_twist_translation_eq_of_normalizations A B _ hN.1
        (hN.2.symm.trans h.1.2) s
      exact ⟨hN,h.2.1,fun d => by rw [hFrame]; exact h.2.2 d⟩
    · exact (hSep.1 N.stableLetter N.sideImage).elim
  have hZ (s : ℝ) : F.chart (toMarkedClass (σ s)) = borderedFNTwistCoordinate i ξ s :=
    Subtype.ext (F.actualTwist ρ (σ s) i s (hT s))
  let V (s : ℝ) := bcPhysicalShiftedTrace (ρ.val.hom u * physicalAxisTranslation A s *
    ρ.val.hom v * (physicalAxisTranslation A s)⁻¹)
  have hV' : HasDerivAt V (-bcTwoLeafAxialTraceSpeed q) (ε * 0) := by
    unfold V
    rw [hU,hV,mul_zero]
    exact hSpeed
  have hD : HasDerivAt f (-bcTwoLeafAxialTraceSpeed q * ε) 0 := by
    have hd := hV'.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul ε)
    rw [mul_one] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards with s
    change f s = V (ε*s)
    unfold f
    rw [←hZ,F.chart.symm_apply_apply]
    exact hDir ρ.val (σ s).val A s (hSame s)
  have hInv := actual_bc_two_leaf_twist_inverse_hasDerivAt q hq
  change HasDerivAt (fun Y => -Real.arcosh (bcTwistTraceScale z.1 * Y - 1)) _ z.2 at hInv
  rw [←hBase] at hInv
  have hh := hInv.comp (0 : ℝ) hD
  convert hh using 1
  · unfold τ
    rw [hX]
    rfl
  · have hs := (actual_bc_two_leaf_axial_trace_speed_pos q hq).ne'
    field_simp [hs]

end WP.V5.Brownian.BC.FiniteForestGeometry
