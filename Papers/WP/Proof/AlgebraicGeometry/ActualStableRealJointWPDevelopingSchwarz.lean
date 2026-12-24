import Papers.WP.Proof.Geometry.ActualCuspClassAreaBoundary
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDiscAutomorphism

/-! Schwarz's lemma controls the actual displacement in the developed half-plane. -/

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

open scoped ComplexConjugate
open Metric

theorem schwarz_cusp {G : ℂ → ℍ} {w z : ℂ} {t : ℝ}
    (ht : 0 < t) (hd : DifferentiableOn ℂ (fun v => (G v : ℂ)) (ball z t))
    (hw : w ∈ ball z t) :
    Real.tanh (dist (G w) (G z) / 2) ≤ dist w z / t := by
  let g := fun v => (G v : ℂ)
  have hi (v : ℂ) (_ : v ∈ ball z t) : 0 < (g v).im := (G v).im_pos
  let a := g z
  have hz : z ∈ Metric.ball z t := Metric.mem_ball_self ht
  have ha : 0 < a.im := hi z hz
  have hn (w : ℂ) (hw : w ∈ Metric.ball z t) : g w - conj a ≠ 0 := by
    intro h
    have he := congrArg Complex.im (sub_eq_zero.mp h)
    rw [Complex.conj_im] at he
    linarith only [he, hi w hw, ha]
  let f := (fun w => g w - a) / (fun w => g w - conj a)
  have hf : DifferentiableOn ℂ f (Metric.ball z t) :=
    (hd.sub_const _).div (hd.sub_const _) hn
  have hz0 : f z = 0 := by simp [f, a]
  have hb : MapsTo f (ball z t) (closedBall (f z) 1) := by
    intro w hw'
    rw [hz0, mem_closedBall, dist_zero_right]
    simp only [f, Pi.div_apply, norm_div]
    rw [div_le_iff₀ (norm_pos_iff.mpr (hn w hw')), one_mul,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im]
    nlinarith only [mul_pos (hi w hw') ha]
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf hb hw
  rw [hz0, dist_zero_right, div_mul_eq_mul_div, one_mul] at h
  rwa [UpperHalfPlane.tanh_half_dist, dist_eq_norm, dist_eq_norm, ← norm_div]

end Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
