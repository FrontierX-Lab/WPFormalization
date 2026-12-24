import Papers.WP.Proof.Local.JointCuspPresmoothing
/-! Normal vectors of minimizing rays on the original compact metric. -/
noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology Manifold ContDiff InnerProductSpace

namespace WP.V5.Spectral.PlanarCutoffs.Mesh
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal
open WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {X : ProperPointedMeasured} (g : SmoothRealization X)

open private ExactRay exact_ray_exists ray_local_unique ray_minimizing from
  Papers.WP.Proof.Local.JointCuspPresmoothing

/-- Minimizing rays and their initial velocities, on all pairs of points. -/
structure Rays where
  path : X → X → ℝ → X
  tangent : X → X → ℂ
  initial : letI := g.charts
    ∀ x y, InitialGeodesic g.weight x (tangent x y) (path x y)
  last : ∀ x y, path x y 1 = y
  size : letI := g.charts
    ∀ x y, Real.sqrt (pointWeight g.weight x) * ‖tangent x y‖ = dist x y

theorem rays_exist {r : ℝ} (hr : 0 < r)
    (hi : letI := g.charts; ENNReal.ofReal r ≤ globalInjectivityRadius g.weight) :
    Nonempty (Rays g) := by
  let _ := g.charts
  have h (x y : X) : ∃ (γ : ℝ → X) (v : ℂ), InitialGeodesic g.weight x v γ ∧
      γ 1 = y ∧ Real.sqrt (pointWeight g.weight x) * ‖v‖ = dist x y :=
    exact_ray_exists g hr hi x y
  choose γ v h₁ h₂ h₃ using h
  exact ⟨⟨γ, v, h₁, h₂, h₃⟩⟩

namespace Rays
variable {g} (L : Rays g)

theorem first (x y : X) : L.path x y 0 = x := (L.initial x y).2.1

theorem shortest (x y : X) : IsN1MinimizingSegment x y (L.path x y) :=
  ray_minimizing g ⟨_, L.initial x y, L.last x y, L.size x y⟩

theorem speed (x y : X) (t : ℝ) :
    letI := g.charts
    curveSpeed g.weight (L.path x y) t = dist x y := by
  let _ := g.charts
  let _ := g.analytic
  exact (initialGeodesic_curveSpeed_eq g.weight (L.initial _ _) g.smooth t).trans (L.size x y)

theorem exp_tangent (x y : X) :
    letI := g.charts
    exponential g.weight x (L.tangent x y) = y := by
  let _ := g.charts
  let _ := g.analytic
  simpa only [one_smul, L.last] using
    exponential_smul_eq_geodesic g.weight g.complete_geodesics (L.initial x y) 1

theorem tangent_exp {r : ℝ} (x : X) (v : ℂ)
    (hi : letI := g.charts; ENNReal.ofReal r ≤ globalInjectivityRadius g.weight)
    (hv : letI := g.charts; Real.sqrt (pointWeight g.weight x) * ‖v‖ < r) :
    letI := g.charts
    L.tangent x (exponential g.weight x v) = v := by
  let _ := g.charts
  let _ := g.analytic
  let y := exponential g.weight x v
  have h₀ : 0 ≤ Real.sqrt (pointWeight g.weight x) * ‖v‖ := by positivity
  have hu := original_intrinsicEDist_exponential_le g.weight g.complete_geodesics g.smooth x v
  rw [← g.metric_eq] at hu
  have h₁ : dist x y ≤ _ := (ENNReal.ofReal_le_ofReal_iff h₀).mp hu
  obtain ⟨s, hs, hn⟩ := exists_original_normal_radius_gt g.weight x
    (((ENNReal.ofReal_lt_ofReal_iff (h₀.trans_lt hv)).mpr hv).trans_le hi)
  obtain ⟨_, _, _, _, _, he, _⟩ := exists_original_normal_inverse g.weight hn
  exact he.injOn ((mem_tangentBall_iff_physical_norm g.weight x s (L.tangent x y)).mpr
    ((L.size x y).trans_lt (h₁.trans_lt hs)))
    ((mem_tangentBall_iff_physical_norm g.weight x s v).mpr hs) (L.exp_tangent x y)

theorem reverse {x y : X}
    (hi : letI := g.charts; ENNReal.ofReal (dist x y) < globalInjectivityRadius g.weight) :
    (fun s : ℝ => L.path y x (1 - s)) = L.path x y := by
  let _ := g.charts
  let _ := g.analytic
  let γ := L.path y x
  let σ := fun s : ℝ => γ (1 - s)
  have hg : IsGeodesicCurve g.weight γ := (L.initial _ _).1
  have hh : IsGeodesicCurve g.weight σ := by
    have h := isGeodesicCurve_rescale g.weight (isGeodesicCurve_translate g.weight hg 1) (-1)
    simpa only [neg_one_mul, neg_add_eq_sub] using h
  have h₀ : σ 0 = x := by simp [σ, γ, L.last]
  have h₁ : σ 1 = y := by simp [σ, γ, L.first]
  let u := fderiv ℝ ((g.atlas.chart (chartIndex g.atlas x)) ∘ σ) 0 (1 : ℝ)
  have hu : InitialGeodesic g.weight x u σ := ⟨hh, h₀, rfl⟩
  refine ray_local_unique g hi (show ExactRay g x y σ from ⟨u, hu, h₁, ?_⟩)
    ⟨_, L.initial x y, L.last x y, L.size x y⟩
  have hc : IsC1Curve g.atlas γ := ⟨hg.1, fun i => (hg.2 i).1.of_le (by simp)⟩
  rw [← initialGeodesic_curveSpeed_eq g.weight hu g.smooth 0]
  change curveSpeed g.weight (γ ∘ fun s => 1 - s) 0 = _
  rw [curveSpeed_comp_real g.weight hc ((hasDerivAt_id' (0 : ℝ)).const_sub 1),
    abs_neg, abs_one, one_mul]
  exact (L.speed y x _).trans (dist_comm y x)

end Rays

end WP.V5.Spectral.PlanarCutoffs.Mesh
