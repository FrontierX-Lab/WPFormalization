import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryWedge

/-! Pointwise bounds for the curvature, connection and cutoff in each direction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical


open ContinuousAlternatingMap
namespace Boundary


open Pieces Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves Physical.Liouville
open scoped Real

variable {hr} {i : Index (families hr)} {x : RealModel (WP.dimension g n)}
  {N : Scalar hr 0}
local notation "V" => RealModel (WP.dimension g n)
local notation "d₀" => WP.dimension g n
local notation "J" => SmoothCurves.rotation d₀
local notation "Ψ" => (N.metrics.connections.potential 0)

theorem mass_axis (hx : x ∈ smoothOpen hr i) (hp : Semipositive N i x)
    (h : V → ℝ) (u : V) :
    let T := axisMass (N.value i) h x u
    ‖u‖ ^ 2 ≤ T ∧ dir u h x ^ 2 ≤ T ∧ ‖N.slope i x u‖ ^ 2 ≤ T ∧ N.levi i x u (J u) ≤ T := by
  let b := burden (N.value i) u (J u) x
  have hb : 0 ≤ b := burden_nonneg (trace_nonpositive hx hp u)
  have h₁ : (4 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  obtain ⟨hc,hd⟩ := axis_bound hx hp u (T := b) le_rfl
  have hs : ‖N.slope i x u‖ ^ 2 ≤ b := by
    have hh := hc.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) h₁)
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (Real.sq_sqrt hb)
  have he := hd.trans (mul_le_of_le_one_left hb h₁)
  change _ ≤ b + _ + _ ∧ _ ≤ b + _ + _ ∧ _ ≤ b + _ + _ ∧ _ ≤ b + _ + _
  have hu := sq_nonneg ‖u‖
  have hh := sq_nonneg (dir u h x)
  exact ⟨le_add_of_nonneg_left (add_nonneg hb hh),
    (le_add_of_nonneg_left hb).trans (le_add_of_nonneg_right hu),
    hs.trans ((le_add_of_nonneg_right hh).trans (le_add_of_nonneg_right hu)),
    he.trans ((le_add_of_nonneg_right hh).trans (le_add_of_nonneg_right hu))⟩

theorem mass_connection (hx : x ∈ smoothOpen hr i) (hp : Semipositive N i x)
    (h : V → ℝ) {B : ℝ} (hb : ‖(reference hr 0).localForm i x‖ ≤ B) (u : V) :
    ‖((Ψ).difference i x) ![u]‖ ^ 2 ≤ 2 * (1 + B ^ 2) * axisMass (N.value i) h x u := by
  obtain ⟨hu,_,hs,_⟩ := mass_axis hx hp h u
  have hq := linear_bound hb u
  have hv := pow_le_pow_left₀ (norm_nonneg _) hq 2
  rw [mul_pow] at hv
  have hw := hv.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
  rw [Potential.difference,Pi.sub_apply, N.connection_eq i hx,
    ContinuousAlternatingMap.sub_apply]
  refine (square_difference _ _).trans ?_
  change 2 * (‖N.slope i x u‖ ^ 2 + _) ≤ _
  rw [mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hs hw) (by norm_num)

theorem mass_transition (hx : x ∈ smoothOpen hr i) (hp : Semipositive N i x)
    (G : Gauge hr) (j : ℕ) {C : ℝ} (hc : ∀ t, ‖fderiv ℝ Real.smoothTransition t‖ ≤ C) (u : V) :
    ‖fderiv ℝ (G.weight j i) x u‖ ^ 2 ≤ C ^ 2 * axisMass (N.value i) (G.height i) x u := by
  have hm := ((G.height_smooth i).contDiffAt
    ((smooth_open hr i).mem_nhds hx)).differentiableAt (by simp)
  let t (z : V) := (j : ℝ) - G.height i z
  have ht : HasFDerivAt t (-fderiv ℝ (G.height i) x) x := hm.hasFDerivAt.const_sub _
  have hs := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (t x)
  have he : fderiv ℝ (G.weight j i) x =
      (fderiv ℝ Real.smoothTransition (t x)).comp (-fderiv ℝ (G.height i) x) :=
    (hs.hasFDerivAt.comp x ht).fderiv
  rw [he, ContinuousLinearMap.comp_apply]
  have h := (fderiv ℝ Real.smoothTransition (t x)).le_opNorm ((-fderiv ℝ (G.height i) x) u)
  refine (pow_le_pow_left₀ (norm_nonneg _) (h.trans
    (mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _))) 2).trans ?_
  rw [mul_pow,_root_.neg_apply,norm_neg,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_left (mass_axis hx hp (G.height i) u).2.1 (sq_nonneg _)


end Boundary

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
