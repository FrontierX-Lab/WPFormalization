import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalFixed

/-! An aligned return fixing a wall endpoint is a positive power of its primitive motion. -/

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

open WP.Geometry.HyperbolicModel.Axial.Classification

include hG

theorem powered [DiscreteTopology G] [IsCancelSMul G ℍ] (hb : LocallyGeodesicBoundary U)
    {j : BoundaryWall U} {y : ℝ} (hy : period o ho j G y)
    {P M : SL(2, ℝ)} (hl : same (link o ho i j) P) (hP : aligned P) {g : G}
    (hm : same (matrix o ho i g) M) {x : ℝ} (hM : neighbors M x)
    (h : (P⁻¹ * M * P) 0 1 = 0 ∨ (P⁻¹ * M * P) 1 0 = 0) :
    ∃ z ≥ y, M = peripheral P z := by
  obtain ⟨k, hk⟩ := fix_shift hG o ho j hy _ (endpoint_fixed hG o ho i hb hy hl hm h)
  have h₀ : same P P := Or.inl rfl
  have he := (hm.symm.trans (frame_link o ho i hl g)).trans ((h₀.mul hk).mul h₀.inv)
  let z := -((k : ℝ) * y)
  have hs : same M (peripheral P z) := by
    rw [peripheral, show -z = (k : ℝ) * y from neg_neg _]
    exact he
  have h₁ : M = peripheral P z := by
    rcases hs with e|e
    · exact e
    have hh : tau M = -tau (peripheral P z) := by
      rw [e, tau, tau, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Matrix.neg_apply,
        neg_add]
    rw [peripheral_trace] at hh
    linarith [hM.left, Real.cosh_pos (z / 2)]
  have hz : 0 < z := by
    have hh := hM.signs.2.2.1
    rw [h₁, peripheral_column] at hh
    have h' := mul_pos_of_neg_of_neg
      (mul_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0) hP.2.2.1) hP.2.2.2
    have h'' := Real.sinh_pos_iff.mp (pos_of_mul_pos_right hh h'.le)
    linarith
  have hk' : (k : ℝ) < 0 := neg_of_mul_neg_left (neg_pos.mp hz) hy.1.le
  have hle : (k : ℝ) ≤ -1 := by
    have h' : k < 0 := by exact_mod_cast hk'
    exact_mod_cast (show k ≤ -1 by omega)
  exact ⟨z, by unfold z; nlinarith [hy.1], h₁⟩

theorem powered_at_left [DiscreteTopology G] [IsCancelSMul G ℍ]
    (hb : LocallyGeodesicBoundary U)
    {j : BoundaryWall U} {y : ℝ} (hy : period o ho j G y)
    {P M : SL(2, ℝ)} (hl : same (link o ho i j) P) (hP : aligned P) {g : G}
    (hm : same (matrix o ho i g) M) {x : ℝ} (hM : neighbors M x)
    (h : leftTip M = leftTip (peripheral P y)) :
    ∃ z ≥ y, M = peripheral P z := by
  apply powered hG o ho i hb hy hl hP hm hM
  left
  apply fixed_tip hM hP
  rw [h, leftTip, (peripheral_ratios hP hy.1).1]

end WP.Geometry.HyperbolicGaps.Normal
