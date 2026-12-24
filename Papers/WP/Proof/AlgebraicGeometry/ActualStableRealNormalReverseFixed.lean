import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalReverse

/-! The opposite limit identifies the reversed return with a peripheral power. -/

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

theorem fixed_far {A P : SL(2, ℝ)} {x : ℝ} (h : neighbors A x) (hp : aligned P)
    (he : farTip A = Real.log (P 0 0 / P 1 0)) : (P⁻¹ * A * P) 1 0 = 0 := by
  have hc := h.signs.2.2.1
  have h₀ := congrArg Real.exp he
  rw [farTip, Real.exp_log (div_pos (left_pos h).2 hc), Real.exp_log (div_pos hp.1 hp.2.2.1),
    div_eq_div_iff hc.ne' hp.2.2.1.ne', mul_comm (P 0 0)] at h₀
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  have h₁ : (A 0 0 - (rate A)⁻¹) * (A 1 1 - (rate A)⁻¹) = A 1 0 * A 0 1 := by
    have hl := h.left_spec.2
    unfold tau at hl
    linear_combination hd - (rate A)⁻¹ * hl - mul_inv_cancel₀ (rate_pos A).ne'
  have h₂ : (A 1 1 - (rate A)⁻¹) * P 0 0 = A 0 1 * P 1 0 := by
    apply mul_left_cancel₀ hc.ne'
    linear_combination P 1 0 * h₁ - (A 1 1 - (rate A)⁻¹) * h₀
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.vecMul, dotProduct]
  linear_combination -P 0 0 * h₀ + P 1 0 * h₂

theorem same.backed {A B : SL(2, ℝ)} (h : same A B) : same A⁻¹ (back B) := by
  rcases h.inv with e|e
  · exact Or.inr (e.trans (neg_neg _).symm)
  exact Or.inl e

include hG in
theorem origin_word {x : ℝ} (hx : period o ho i G x)
    {A : SL(2, ℝ)} {g : G} (ha : same (matrix o ho i g) A) :
    ∃ k : G, same (matrix o ho i k) (origin A x) := by
  obtain ⟨u, _, hu⟩ := shift_fix hG o ho i hx (-1)
  rw [Int.cast_neg, Int.cast_one, neg_one_mul] at hu
  refine ⟨(g * u)⁻¹, ?_⟩
  rw [← matrix_inv, matrix_mul]
  exact (ha.mul hu).backed

theorem opposite_word {x : ℝ} (hx : period o ho i G x)
    {A : SL(2, ℝ)} {g : G} (ha : same (matrix o ho i g) A) :
    ∃ k : G, move hG k i = move hG g⁻¹ i ∧ same (matrix o ho i k) (opposite A x) := by
  obtain ⟨u, hu, he⟩ := shift_fix hG o ho i hx 1
  rw [Int.cast_one, one_mul] at he
  refine ⟨g⁻¹ * u, by rw [move_mul, hu], ?_⟩
  rw [matrix_mul, ← matrix_inv]
  exact ha.backed.mul he

include hG in
theorem powered_at_right [DiscreteTopology G] [IsCancelSMul G ℍ]
    (hb : LocallyGeodesicBoundary U) {x : ℝ} (hx : period o ho i G x)
    {j : BoundaryWall U} {y : ℝ} (hy : period o ho j G y)
    {P M : SL(2, ℝ)} (hl : same (link o ho i j) P) (hP : aligned P) {g : G}
    (hm : same (matrix o ho i g) M) (hM : neighbors M x)
    (h : rightTip M x = farTip (peripheral P y)) :
    ∃ z ≥ y, origin M x = peripheral P z := by
  obtain ⟨k, hk⟩ := origin_word hG o ho i hx hm
  apply powered hG o ho i hb hy hl hP hk (origin_neighbors hM)
  right
  apply fixed_far (origin_neighbors hM) hP
  rw [← opposite_tip (origin_neighbors hM), opposite_origin, h, farTip,
    (peripheral_ratios hP hy.1).2]

end WP.Geometry.HyperbolicGaps.Normal
