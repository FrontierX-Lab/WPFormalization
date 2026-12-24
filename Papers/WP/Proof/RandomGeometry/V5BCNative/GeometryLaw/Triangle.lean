import Papers.WP.Proof.Geometry.SemiIdealBoundary
import Papers.WP.Proof.Geometry.SemiIdealArea
import Papers.WP.Proof.RandomGeometry.V5BCNative.Common.AngleSpine

/-! A fixed curvature −1 ideal triangle and explicit oriented boundary coordinates.
The ideal vertices are 0, 1, infinity, in this order. No abstract surface or
unspecified triangle decoder is part of these definitions. -/
noncomputable section
open scoped UpperHalfPlane ENNReal
open MeasureTheory Set
namespace WP.V5.Brownian.BC.Geometry
open WP.Geometry.HyperbolicGaussBonnet

def triangleRegion : Set ℍ := closedSemiIdealTriangle (1/2) (1/2) 0 Real.pi
abbrev Triangle := triangleRegion

def triangleArea : Measure Triangle := volume.comap (Subtype.val : Triangle → ℍ)

theorem triangleRegion_measurable : MeasurableSet triangleRegion :=
  (isClosed_closedSemiIdealTriangle _ _ _ _).measurableSet

theorem triangleArea_mass : triangleArea univ = ENNReal.ofReal Real.pi := by
  rw [triangleArea, comap_subtype_coe_apply triangleRegion_measurable,
    image_univ, Subtype.range_coe]
  simpa only [triangleRegion, sub_zero] using volume_closedSemiIdealTriangle
    (1/2) (1/2) 0 Real.pi (by norm_num) le_rfl Real.pi_pos.le le_rfl

/-- Boundary 0 runs 0→1, boundary 1 runs 1→∞, boundary 2 runs ∞→0.
All parameters are hyperbolic arc length, with orientation keeping the triangle
on the left. The first formula parametrizes the semicircle, not its chord. -/
def sidePoint (j : Fin 3) (t : ℝ) : ℍ :=
  if j = 0 then
    ⟨⟨Real.exp (2*t) / (1 + Real.exp (2*t)),
       Real.exp t / (1 + Real.exp (2*t))⟩,
      div_pos (Real.exp_pos _) (by positivity)⟩
  else if j = 1 then ⟨⟨1, Real.exp t⟩, Real.exp_pos _⟩
  else ⟨⟨0, Real.exp (-t)⟩, Real.exp_pos _⟩

/-- Literal membership of these explicit geodesic coordinates. This normal
coordinate fact is kept separate from any random-surface statement. -/
theorem sidePoint_mem (j : Fin 3) (t : ℝ) : sidePoint j t ∈ triangleRegion := by
  have he : Real.exp (2*t) = Real.exp t ^ 2 := by rw [two_mul, Real.exp_add, pow_two]
  have hp := Real.exp_pos t
  fin_cases j <;> norm_num [sidePoint, triangleRegion, closedSemiIdealTriangle, he]
  · refine ⟨by positivity, ?_, ?_⟩
    · apply (div_le_iff₀ (by positivity : 0 < 1 + Real.exp t ^ 2)).mpr
      nlinarith
    · have hd : 1 + Real.exp t ^ 2 ≠ 0 := by positivity
      field_simp
      nlinarith [sq_nonneg (Real.exp t)]
  · positivity
  · positivity

def triangleSide (j : Fin 3) (t : ℝ) : Triangle := ⟨sidePoint j t, sidePoint_mem j t⟩

/-- These are opposite-side lambda lengths in the order (01,1∞,∞0).
The root relative gauge will be 1; it is not physical lambda normalization. -/
abbrev LambdaTriple := Fin 3 → ℝ

/-- Euclidean diameters at 0 and 1, and height at infinity, for BC (5):
lambda = sqrt(2 exp(signed distance)). The sqrt(2) factors are intentional. -/
def horocycleData (L : LambdaTriple) : ℝ × ℝ × ℝ :=
  (Real.sqrt 2 * L 1 / (L 0 * L 2),
   Real.sqrt 2 * L 2 / (L 0 * L 1),
   L 1 * L 2 / (Real.sqrt 2 * L 0))

/-- Signed arclength midpoints between the endpoint horocycles, in the three
oriented boundary coordinates above. Gluing t to c_source+c_target−t reverses
the edge orientation and matches the same endpoint decorations. -/
def sideCentre (L : LambdaTriple) (j : Fin 3) : ℝ :=
  let d := horocycleData L
  if j = 0 then (Real.log d.1 - Real.log d.2.1) / 2
  else if j = 1 then (Real.log d.2.1 + Real.log d.2.2) / 2
  else (-Real.log d.2.2 - Real.log d.1) / 2

def pennerLambda (signedLength : ℝ) : ℝ := Real.sqrt 2 * Real.exp (signedLength / 2)

/-- The origin decoration's length contributed by one cubic triangle, in
the literal H² curvature −1 convention. BC's printed (6) omits sqrt(2)
relative to its printed (5); that source discrepancy is documented separately. -/
def cubicOriginLength (L : LambdaTriple) : ℝ :=
  Real.sqrt 2 * (L 0 / (L 1 * L 2) + L 1 / (L 0 * L 2) + L 2 / (L 0 * L 1))

/-- At a leaf the two vertical sides are paired by z↦z−1. Only side 0
is incident to a tree edge. The ideal vertex infinity is the actual leaf cusp,
with zero decoration in the EP limit; it is not an internal type-zero child. -/
def foldedLeafOriginLength (incomingLambda : ℝ) : ℝ :=
  2 * Real.sqrt 2 / incomingLambda

def triangleProbability : Measure Triangle :=
  (ENNReal.ofReal Real.pi)⁻¹ • triangleArea

theorem triangleProbability_probability : IsProbabilityMeasure triangleProbability := by
  constructor
  rw [triangleProbability, Measure.smul_apply, triangleArea_mass]
  exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr Real.pi_pos))
    ENNReal.ofReal_ne_top

end WP.V5.Brownian.BC.Geometry
