import Papers.WP.Proof.Geometry.QuotientHausdorff.Projection
import Mathlib.Topology.Homotopy.Path

/-! The boundary subarc of a lifted boundary-parallel arc has no greater
physical length when both project without repeated points. -/

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory Metric unitInterval
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicModel WP.V5.Stage1.QuotientH1

/-- Along a connected set, the distance to one endpoint takes all values
up to its distance from the other endpoint. This bounds their distance by
the one-dimensional Hausdorff measure of the set. -/
theorem ofReal_dist_le_hausdorff_one_of_isPreconnected
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (S : Set X) (hS : IsPreconnected S)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    ENNReal.ofReal (dist x y) ≤ (Measure.hausdorffMeasure 1 : Measure X) S := by
  let d : X → ℝ := fun z => dist x z
  have hLip : LipschitzWith 1 d := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    change dist (dist x a) (dist x b) ≤ (1 : ℝ) * dist a b
    rw [Real.dist_eq, one_mul, abs_le]
    constructor
    · linarith [dist_triangle x a b]
    · linarith [dist_triangle x b a, dist_comm a b]
  have hconn : IsPreconnected (d '' S) := hS.image d hLip.continuous.continuousOn
  have h0 : 0 ∈ d '' S := ⟨x, hx, dist_self x⟩
  have h1 : dist x y ∈ d '' S := ⟨y, hy, rfl⟩
  have hsub : Icc 0 (dist x y) ⊆ d '' S :=
    (isPreconnected_iff_ordConnected.mp hconn).out h0 h1
  calc
    _ = (Measure.hausdorffMeasure 1 : Measure ℝ) (Icc 0 (dist x y)) := by
      rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero]
    _ ≤ (Measure.hausdorffMeasure 1 : Measure ℝ) (d '' S) := measure_mono hsub
    _ ≤ _ := by
      simpa using hLip.hausdorffMeasure_image_le (by norm_num : 0 ≤ (1 : ℝ)) S

/-- A simple lifted arc on the actual quotient is at least as long as
the corresponding geodesic boundary subarc between its lifted endpoints. -/
theorem actual_waist_subarc_hausdorff_one_le_arc
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (p : C(I, ℍ)) (hp : InjOn (OrbitSurface.projection Γ) (range p))
    (axis : ℝ → ℍ) (hIso : Isometry axis) {s t : ℝ} (hst : s ≤ t)
    (h₀ : p 0 = axis s) (h₁ : p 1 = axis t)
    (hAxis : InjOn (OrbitSurface.projection Γ) (axis '' Icc s t)) :
    (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
        (OrbitSurface.projection Γ '' (axis '' Icc s t)) ≤
      (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
        (OrbitSurface.projection Γ '' range p) := by
  rw [projection_hausdorff_one_image Γ _
      (isCompact_Icc.image hIso.continuous).measurableSet hAxis,
    projection_hausdorff_one_image Γ _ (isCompact_range p.continuous).measurableSet hp,
    hIso.hausdorffMeasure_image (Or.inl (by norm_num : 0 ≤ (1 : ℝ))),
    hausdorffMeasure_real, Real.volume_Icc]
  have hbound := ofReal_dist_le_hausdorff_one_of_isPreconnected (range p)
    (isPreconnected_range p.continuous) (mem_range_self 0) (mem_range_self 1)
  simpa only [h₀, h₁, hIso.dist_eq, Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] using hbound

end WP.Spectral.RelativeGeodesic
