import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalReverseFixed

/-! A left endpoint on a peripheral wall is never the right endpoint of an incoming gap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods

theorem fixed_opposite {A P : SL(2, ℝ)} {x : ℝ} (h : neighbors A x) (hp : aligned P)
    (he : farTip A = Real.log (P 0 1 / P 1 1)) : (P⁻¹ * A * P) 0 1 = 0 := by
  have hc := h.signs.2.2.1
  have h₀ := congrArg Real.exp he
  rw [farTip, Real.exp_log (div_pos (left_pos h).2 hc),
    Real.exp_log (div_pos_of_neg_of_neg hp.2.1 hp.2.2.2),
    div_eq_div_iff hc.ne' hp.2.2.2.ne, mul_comm (P 0 1)] at h₀
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  have h₁ : (A 0 0 - (rate A)⁻¹) * (A 1 1 - (rate A)⁻¹) = A 1 0 * A 0 1 := by
    have hl := h.left_spec.2
    unfold tau at hl
    linear_combination hd - (rate A)⁻¹ * hl - mul_inv_cancel₀ (rate_pos A).ne'
  have h₂ : (A 1 1 - (rate A)⁻¹) * P 0 1 = A 0 1 * P 1 1 := by
    apply mul_left_cancel₀ hc.ne'
    linear_combination P 1 1 * h₁ - (A 1 1 - (rate A)⁻¹) * h₀
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.vecMul, dotProduct]
  linear_combination P 0 1 * h₀ - P 1 1 * h₂

include hG in
theorem no_incoming_endpoint [DiscreteTopology G] [IsCancelSMul G ℍ]
    (hb : LocallyGeodesicBoundary U) {x : ℝ} (hx : period o ho i G x)
    {j : BoundaryWall U} {y : ℝ} (hy : period o ho j G y)
    {P M : SL(2, ℝ)} (hl : same (link o ho i j) P) (hP : aligned P) {g : G}
    (hm : same (matrix o ho i g) M) (hM : neighbors M x) :
    rightTip M x ≠ leftTip (peripheral P y) := by
  intro he
  obtain ⟨k,hk⟩ := origin_word hG o ho i hx hm
  have hu := origin_neighbors hM
  rw [← opposite_origin M x, opposite_tip hu] at he
  have ht := he
  rw [leftTip,(peripheral_ratios hP hy.1).1] at ht
  obtain ⟨z,hz,hz'⟩ := powered hG o ho i hb hy hl hP hk hu
    (Or.inl (fixed_opposite hu hP ht))
  rw [hz', farTip, (peripheral_ratios hP (hy.1.trans_le hz)).2] at ht
  have h := P.property
  rw [Matrix.det_fin_two] at h
  apply_fun Real.exp at ht
  rw [Real.exp_log (div_pos hP.1 hP.2.2.1),
    Real.exp_log (div_pos_of_neg_of_neg hP.2.1 hP.2.2.2),
    div_eq_div_iff hP.2.2.1.ne' hP.2.2.2.ne] at ht
  linarith

end WP.Geometry.HyperbolicGaps.Normal
