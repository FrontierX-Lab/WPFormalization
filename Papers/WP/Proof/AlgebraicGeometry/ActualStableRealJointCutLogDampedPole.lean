import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLogDamped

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


theorem damped_pole (hf : AnalyticAt ℂ f (c x)) (hz : f (c x) ≠ 0)
    (hw : ContDiffAt ℝ ∞ w x) (hp : 0 < w x)
    (he : ρ =ᶠ[𝓝 x] squareWeight f w) (hu : ρ x ≤ 1) (u : E)
    {m B C T : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) (hc : m * scale (ρ x) ≤ C)
    (hb : ‖fderiv ℝ (fun z => Real.log (w z)) x‖ ≤ B)
    (ht : ‖u‖ ^ 2 ≤ T) (hn : ‖normal ρ x u‖ ^ 2 ≤ T)
    (ht' : ‖J u‖ ^ 2 ≤ T) (hn' : ‖normal ρ x (J u)‖ ^ 2 ≤ T) :
    (m * ‖(f (c x))⁻¹ * fderiv ℝ (f ∘ c) x u‖) ^ 2 ≤ (B ^ 2 + C ^ 2) * T := by
  have h₁ := damped_direction hf hz hw hp he hu u hm hc hb ht hn
  have h₂ := damped_direction hf hz hw hp he hu (J u) hm hc hb ht' hn'
  have he' : 4 * ‖(f (c x))⁻¹ * fderiv ℝ (f ∘ c) x u‖ ^ 2 =
      (dir u (logDepth f) x) ^ 2 + (dir (J u) (logDepth f) x) ^ 2 := by
    rw [logDepth_square hf hz,norm_mul,norm_inv,mul_pow,inv_pow]
    ring
  nlinarith only [h₁,h₂,congrArg (fun v => m ^ 2 * v) he']

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli
