import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.KleinVertexStar
import Papers.WP.Proof.Geometry.ConvexGeodesicBoundaryCrossing

/-! The actual lift of a geodesic dart is fixed by its local injective
chart, its literal basepoint and the original projected parametrization. -/

noncomputable section
set_option autoImplicit false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

/-- Two genuine geodesic parametrizations projecting to the same original
path agree everywhere once their common starting point is fixed in a
projection-injective physical chart. -/
theorem actual_geodesic_rays_eq_of_same_projected_dart
    (Γ : Subgroup SL(2, ℝ)) (z : ℍ) (r : ℝ) (hr : 0 < r)
    (hBall : InjOn (OrbitSurface.projection Γ) (ball z r))
    (a b : ℝ → ℍ) (ha : Isometry a) (hb : Isometry b)
    (ha₀ : a 0 = z) (hb₀ : b 0 = z)
    (hπ : ∀ t, OrbitSurface.projection Γ (a t) = OrbitSurface.projection Γ (b t)) :
    a = b := by
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  have haδ : a δ ∈ ball z r := by
    rw [mem_ball,← ha₀,ha.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hδ]
    exact half_lt_self hr
  have hbδ : b δ ∈ ball z r := by
    rw [mem_ball,← hb₀,hb.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hδ]
    exact half_lt_self hr
  have hClose := hBall haδ hbδ (hπ δ)
  have hDistinct : a 0 ≠ a δ := ha.injective.ne hδ.ne
  have hRange := line_range_eq_of_two_points a b ha hb hDistinct
    (mem_range_self 0) (mem_range_self δ)
    ⟨0,hb₀.trans ha₀.symm⟩ ⟨δ,hClose.symm⟩
  funext t
  obtain ⟨u,hu⟩ := hRange ▸ mem_range_self (f := a) t
  have hD₀ : dist (a t) (a 0) = dist (b u) (b 0) := by rw [hu,ha₀,hb₀]
  have hD₁ : dist (a t) (a δ) = dist (b u) (b δ) := by rw [hu,hClose]
  rw [ha.dist_eq,hb.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero] at hD₀
  rw [ha.dist_eq,hb.dist_eq,Real.dist_eq,Real.dist_eq] at hD₁
  have hSquare₀ : t^2 = u^2 := by
    have hh := congrArg (fun s : ℝ => s^2) hD₀
    change |t|^2 = |u|^2 at hh
    simpa only [sq_abs] using hh
  have hSquare₁ : (t - δ)^2 = (u - δ)^2 := by
    have hh := congrArg (fun s : ℝ => s^2) hD₁
    change |t - δ|^2 = |u - δ|^2 at hh
    simpa only [sq_abs] using hh
  have hProd : (t - u)*δ = 0 := by nlinarith only [hSquare₀,hSquare₁]
  have htu := sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_right hδ.ne')
  exact hu.symm.trans (congrArg b htu.symm)

end WP.V5.Stage1.GeodesicNeighborhood
