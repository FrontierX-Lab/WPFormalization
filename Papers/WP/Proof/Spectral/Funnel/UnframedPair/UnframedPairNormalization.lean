import Papers.WP.Proof.Spectral.Funnel.UnframedPair.TraceTwoFraming

/-! The actual trace conditions determine the WHOLE generated subgroup up to
one SL conjugator. Neither a positive cusp frame nor a geometry-result field
is assumed. Inverting BOTH cusp generators preserves their product trace. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UnframedPairProof
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ParabolicPairProof
open scoped MatrixGroups Pointwise

lemma inverse_pair_closure (X Y : SL(2,ℝ)) :
    Subgroup.closure {X⁻¹,Y⁻¹}=Subgroup.closure {X,Y} := by
  simpa only [Set.inv_insert,Set.inv_singleton] using Subgroup.closure_inv ({X,Y} : Set SL(2,ℝ))

lemma inverse_pair_trace (X Y : SL(2,ℝ)) :
    Matrix.trace (X⁻¹*Y⁻¹).val=Matrix.trace (X*Y).val := by
  have he : X⁻¹*Y⁻¹=(Y*X)⁻¹ := by group
  rw [he,WP.Geometry.HyperbolicModel.Axial.Uniqueness.trace_inv]
  exact Matrix.trace_mul_comm _ _

/-- ONLY genuine trace conditions on the actual matrices. A nonidentity
first parabolic and its elementary frame are derived, not supplied. -/
theorem unframed_pair_normalization (X Y : SL(2,ℝ)) (w : ℝ) (hw : 0 < w)
    (hX : Matrix.trace X.val=2) (hY : Matrix.trace Y.val=2)
    (hXY : Matrix.trace (X*Y).val=2-w^2) :
    ∃ C : SL(2,ℝ),
      ((C*X*C⁻¹=parabolicA w ∧ C*Y*C⁻¹=parabolicB w) ∨
        (C*X*C⁻¹=(parabolicA w)⁻¹ ∧ C*Y*C⁻¹=(parabolicB w)⁻¹)) ∧
      (Subgroup.closure {X,Y}).map (MulAut.conj C).toMonoidHom=twoParabolicSLGroup w := by
  have hne : X≠1 := by
    intro he
    rw [he,one_mul,hY] at hXY
    nlinarith [sq_pos_of_pos hw]
  obtain ⟨P,a,ha,hframe⟩:=trace_two_has_frame X hX hne
  by_cases hpos : 0 < a
  · obtain ⟨C,h1,h2,hC⟩:=normalized_framed_group X Y P a w hpos hw hframe hY hXY
    exact ⟨C,Or.inl ⟨h1,h2⟩,hC⟩
  · have hneg : 0 < -a := by rcases lt_or_gt_of_ne ha with h|h <;> linarith
    have hframeInv : P*X⁻¹*P⁻¹=parabolicA (-a) := by
      calc
        _=(P*X*P⁻¹)⁻¹ := by group
        _=(parabolicA a)⁻¹ := by rw [hframe]
        _=_ := parabolicA_inv a
    have hYInv : Matrix.trace (Y⁻¹).val=2 := (WP.Geometry.HyperbolicModel.Axial.Uniqueness.trace_inv Y).trans hY
    have hXYInv : Matrix.trace (X⁻¹*Y⁻¹).val=2-w^2 := (inverse_pair_trace X Y).trans hXY
    obtain ⟨C,h1,h2,hC⟩:=normalized_framed_group X⁻¹ Y⁻¹ P (-a) w hneg hw hframeInv hYInv hXYInv
    refine ⟨C,Or.inr ⟨?_,?_⟩,by rwa [inverse_pair_closure] at hC⟩
    · calc
        C*X*C⁻¹=(C*X⁻¹*C⁻¹)⁻¹ := by group
        _=_ := congrArg Inv.inv h1
    · calc
        C*Y*C⁻¹=(C*Y⁻¹*C⁻¹)⁻¹ := by group
        _=_ := congrArg Inv.inv h2

/-- Projection retains the original complete-group conclusion. -/
theorem unframed_pair_group_normalization (X Y : SL(2,ℝ)) (w : ℝ) (hw : 0 < w)
    (hX : Matrix.trace X.val=2) (hY : Matrix.trace Y.val=2)
    (hXY : Matrix.trace (X*Y).val=2-w^2) :
    ∃ C : SL(2,ℝ),
      (Subgroup.closure {X,Y}).map (MulAut.conj C).toMonoidHom=twoParabolicSLGroup w := by
  obtain ⟨C,_,hC⟩:=unframed_pair_normalization X Y w hw hX hY hXY
  exact ⟨C,hC⟩

end WP.V5.Spectral.UnframedPairProof
