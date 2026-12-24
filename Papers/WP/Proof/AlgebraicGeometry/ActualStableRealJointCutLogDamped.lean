import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLogSplit

/-! Compare the shrinking annuli with the logarithmic height at the collision divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge






open Poincare Boundary Pieces.Moving.FibreIntegral SmoothCurves
local notation "J" => SmoothCurves.rotation d
local notation "c" => complexify d
variable {x : RealModel d} {ρ : RealModel d → ℝ}

variable {f : Model d → ℂ} {w : RealModel d → ℝ}


theorem damped_direction (hf : AnalyticAt ℂ f (c x)) (hz : f (c x) ≠ 0)
    (hw : ContDiffAt ℝ ∞ w x) (hp : 0 < w x)
    (he : ρ =ᶠ[𝓝 x] squareWeight f w) (hu : ρ x ≤ 1) (u : E)
    {m B C T : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) (hc : m * scale (ρ x) ≤ C)
    (hb : ‖fderiv ℝ (fun z => Real.log (w z)) x‖ ≤ B)
    (ht : ‖u‖ ^ 2 ≤ T) (hn : ‖normal ρ x u‖ ^ 2 ≤ T) :
    (m * dir u (logDepth f) x) ^ 2 ≤ 2 * (B ^ 2 + C ^ 2) * T := by
  have hs := scale_pos (show 0 < ρ x from
    he.self_of_nhds.symm ▸ (depth_regular hf hz hw hp).2) hu
  let L := fderiv ℝ (fun z => Real.log (w z)) x
  have hd : ‖L u‖ ≤ B * ‖u‖ := (L.le_opNorm u).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have h₁ : (m * L u) ^ 2 ≤ B ^ 2 * T := by
    have ha : ‖m * L u‖ ≤ B * ‖u‖ := by
      rw [norm_mul,Real.norm_of_nonneg hm.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hm.2).trans hd
    have h := pow_le_pow_left₀ (norm_nonneg _) ha 2
    rw [Real.norm_eq_abs,sq_abs,mul_pow B] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
  have h₂ : (m * scale (ρ x) * normal ρ x u) ^ 2 ≤ C ^ 2 * T := by
    rw [Real.norm_eq_abs,sq_abs] at hn
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg hm.1 hs.le) hc _) hn
      (sq_nonneg _) (sq_nonneg _)
  rw [depth_split hf hz hw hp he hu,mul_sub,← mul_assoc]
  change (m * L u - _) ^ 2 ≤ _
  nlinarith only [h₁,h₂,sq_nonneg (m * L u + m * scale (ρ x) * normal ρ x u)]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli
