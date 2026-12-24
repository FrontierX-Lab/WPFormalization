import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableHeight
import Papers.WP.Proof.Geometry.ActualIdealTruncation
import Papers.WP.Proof.Geometry.DirichletCompactLift

/-! A uniform estimate for the distance travelled through a deep cusp. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Filter

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
local notation "SL₂" => SL(2, ℝ)

theorem lower_depth {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ q : ℝ, 2 * ((|q|/2)^2 + actualHorocycleHeight q ε ^ 2 +
      actualHorocycleHeight q ε ^ 2) ≤ actualHorocycleHeight q δ ^ 2 := by
  let T := 1 / (2 * Real.sinh ε)
  have ht : 0 < T := one_div_pos.mpr (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he))
  let S := 2*T+1
  have hs : 0 < S := by dsimp [S]; positivity
  refine ⟨Real.arsinh (1 / (2*S)),Real.arsinh_pos_iff.mpr (by positivity),fun q => ?_⟩
  have ha : actualHorocycleHeight q ε = |q| * T := by
    simp [actualHorocycleHeight,T,div_eq_mul_inv]
  have hb : actualHorocycleHeight q (Real.arsinh (1 / (2*S))) = |q| * S := by
    unfold actualHorocycleHeight
    rw [Real.sinh_arsinh]
    field_simp
  rw [ha,hb]
  have hc : 2 * ((1/2:ℝ)^2 + T^2 + T^2) ≤ S ^ 2 := by
    dsimp [S]
    nlinarith
  convert mul_le_mul_of_nonneg_left hc (sq_nonneg |q|) using 1 <;> ring

theorem deep_segment {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ)
    (ht : ∀ q : ℝ, 2 * ((|q|/2)^2 + actualHorocycleHeight q ε ^ 2 +
      actualHorocycleHeight q ε ^ 2) ≤ actualHorocycleHeight q δ ^ 2)
    (Γ : Subgroup SL₂) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (b : Γ) (hb : b ∈ primitiveParabolics Γ)
    (x y z : ℍ) (hz : z ∈ dirichletCell Γ x) (hw : dist x y + dist y z = dist x z)
    (hx : x ∉ displacementRegion b ε) (hy : y ∈ displacementRegion b δ) :
    z ∈ displacementRegion b ε := by
  obtain ⟨A,q,hq,hA⟩ := exists_nonzero_parabolic_frame Γ b hb
  rw [mem_displacementRegion_iff_actual_height A b q ε he hA] at hx ⊢
  rw [mem_displacementRegion_iff_actual_height A b q δ hd hA] at hy
  by_contra hn
  have hw' : dist (A⁻¹ • x) (A⁻¹ • y) + dist (A⁻¹ • y) (A⁻¹ • z) =
      dist (A⁻¹ • x) (A⁻¹ • z) := by
    simpa only [(isometry_smul ℍ A⁻¹).dist_eq] using hw
  have hc := height _ _ _ hw'
  have ha := dirichletCell_frame_strip Γ A b q hq hA x z hz
  have ha' := sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2
  have hb' := pow_le_pow_left₀ (A⁻¹ • x).im_pos.le (not_lt.mp hx) 2
  have hc' := pow_le_pow_left₀ (A⁻¹ • z).im_pos.le (not_lt.mp hn) 2
  have hy' := pow_lt_pow_left₀ hy (actualHorocycleHeight_pos q δ hq hd).le (by decide : 2 ≠ 0)
  linarith only [hy',ha',hb',hc',hc,ht q]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
