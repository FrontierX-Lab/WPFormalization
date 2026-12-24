import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingSchwarz
import Papers.WP.Proof.Geometry.CayleyAreaChange

/-! Analyticity above a finite height suffices for every fixed horizontal period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped MatrixGroups UpperHalfPlane Topology ENNReal ContDiff Manifold
open Filter MeasureTheory Set
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
namespace Holonomy.Goldman.Periods.Filling.Developing
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open Axial Axial.Classification Axial.AxisClassification
variable {Γ Δ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
   [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

open Metric WP.Geometry.HyperbolicArea

theorem shrinking_period (G : ℍ → ℍ) (Y : ℝ)
    (h : ∀ w : ℍ, Y < w.im → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ G w)
    (q ε : ℝ) (he : 0 < ε) :
    ∃ M : ℝ, ∀ z : ℍ, M < z.im → dist (G z) (G (q +ᵥ z)) < 2 * ε := by
  have ht : 0 < Real.tanh ε := by
    simpa using (tanh_lt_tanh_iff 0 ε).mpr he
  let t := |q| / Real.tanh ε + 1
  have hq : |q| / Real.tanh ε < t := lt_add_one _
  have hp : 0 < t := lt_of_le_of_lt (by positivity) hq
  have hqt : |q| / t < Real.tanh ε := by
    rw [div_lt_iff₀ hp, mul_comm]
    exact (div_lt_iff₀ ht).mp hq
  have hl : |q| < t := (div_lt_one hp).mp (hqt.trans (Real.tanh_lt_one ε))
  refine ⟨max 0 Y + t, ?_⟩
  intro z hz
  let g : ℂ → ℍ := G ∘ UpperHalfPlane.ofComplex
  have hd : DifferentiableOn ℂ (fun v => (g v : ℂ)) (ball (z : ℂ) t) := by
    intro v hv
    have hm := (Complex.abs_im_le_norm ((z : ℂ) - v)).trans_lt
      (show ‖(z : ℂ) - v‖ < t by rw [← dist_eq_norm, dist_comm]; exact hv)
    have hu := (le_abs_self _).trans_lt hm
    rw [Complex.sub_im] at hu
    have hi : max 0 Y < v.im := by change z.im - v.im < t at hu; linarith
    have hy : 0 < v.im := (le_max_left _ _).trans_lt hi
    have hb := h (UpperHalfPlane.ofComplex v) (by
      change Y < ((UpperHalfPlane.ofComplex v : ℍ) : ℂ).im
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hy]
      exact (le_max_right _ _).trans_lt hi)
    have hw := hb.comp v (UpperHalfPlane.contMDiffAt_ofComplex hy)
    have ha := (UpperHalfPlane.contMDiff_coe _).comp v hw
    exact (ha.contDiffAt.differentiableAt (by simp)).differentiableWithinAt
  have hw : dist ((q +ᵥ z : ℍ) : ℂ) (z : ℂ) = |q| := by
    rw [dist_eq_norm, UpperHalfPlane.coe_vadd, add_sub_cancel_right,
      Complex.norm_real, Real.norm_eq_abs]
  have hu := schwarz_cusp hp hd (mem_ball.mpr (hw.trans_lt hl))
  simp only [g, Function.comp_apply, UpperHalfPlane.ofComplex_apply, hw] at hu
  have hj := (tanh_lt_tanh_iff _ _).mp (hu.trans_lt hqt)
  rw [dist_comm]
  linarith

end Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
