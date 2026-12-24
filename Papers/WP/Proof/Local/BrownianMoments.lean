import Papers.WP.Proof.Local.ConformalWitness.NativeBrownianCriterion

/-! Moments of the two upper half-plane displacements of a point process. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology ContDiff Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

namespace BrownianEstimates

variable {X : Type*}

def dx (pointFrom : ℍ → X → ℝ≥0 → ℍ) (z : ℍ) (h : ℝ≥0) (p : X) : ℝ :=
  (pointFrom z p h).re - z.re

def dy (pointFrom : ℍ → X → ℝ≥0 → ℍ) (z : ℍ) (h : ℝ≥0) (p : X) : ℝ :=
  (pointFrom z p h).im - z.im

/-- First, second and fourth moments for the projected diffusion. -/
structure PointMoments [MeasurableSpace X] (μ : Measure X)
    (pointFrom : ℍ → X → ℝ≥0 → ℍ) : Prop where
  integrable_x (z : ℍ) (h : ℝ≥0) : Integrable (dx pointFrom z h) μ
  integrable_y (z : ℍ) (h : ℝ≥0) : Integrable (dy pointFrom z h) μ
  integrable_x2 (z : ℍ) (h : ℝ≥0) : Integrable (fun p => dx pointFrom z h p ^ 2) μ
  integrable_y2 (z : ℍ) (h : ℝ≥0) : Integrable (fun p => dy pointFrom z h p ^ 2) μ
  integrable_x4 (z : ℍ) (h : ℝ≥0) : Integrable (fun p => dx pointFrom z h p ^ 4) μ
  integrable_y4 (z : ℍ) (h : ℝ≥0) : Integrable (fun p => dy pointFrom z h p ^ 4) μ
  mean_x (z : ℍ) (h : ℝ≥0) : (∫ p, dx pointFrom z h p ∂μ) = 0
  mean_y (z : ℍ) (h : ℝ≥0) : (∫ p, dy pointFrom z h p ∂μ) = 0
  mean_xy (z : ℍ) (h : ℝ≥0) : (∫ p, dx pointFrom z h p * dy pointFrom z h p ∂μ) = 0
  second_x (z : ℍ) (h : ℝ≥0) :
    (∫ p, dx pointFrom z h p ^ 2 ∂μ) = z.im ^ 2 * (Real.exp (h : ℝ) - 1)
  second_y (z : ℍ) (h : ℝ≥0) :
    (∫ p, dy pointFrom z h p ^ 2 ∂μ) = z.im ^ 2 * (Real.exp (h : ℝ) - 1)
  fourth_x (z : ℍ) : HasDerivWithinAt
    (fun h : ℝ => ∫ p, dx pointFrom z h.toNNReal p ^ 4 ∂μ) 0 (Ici 0) 0
  fourth_y (z : ℍ) : HasDerivWithinAt
    (fun h : ℝ => ∫ p, dy pointFrom z h.toNNReal p ^ 4 ∂μ) 0 (Ici 0) 0

end BrownianEstimates
end WP.V5.Local.ConformalWitness.AnchoredHull
