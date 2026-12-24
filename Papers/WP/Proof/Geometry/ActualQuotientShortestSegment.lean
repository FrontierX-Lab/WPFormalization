import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.Segments
import Papers.WP.Proof.Geometry.HyperbolicDirichletOrbit

/-! Two distinct actual quotient points are joined by a shortest projected
hyperbolic segment which is embedded, including both endpoints. -/

noncomputable section
set_option autoImplicit false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.OrbitSurface

open WP.Geometry.HyperbolicDirichlet WP.V5.Stage1.FirstExteriorArc

/-- Use a nearest actual deck translate of the endpoint. If two
parameters project to the same quotient point, translating the first
initial segment and deleting the excess shortens the nearest orbit
distance. -/
theorem exists_actual_shortest_projected_segment
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (x y : ℍ) (hxy : projection Γ x ≠ projection Γ y) :
    ∃ (g : Γ) (a : ℝ → ℍ) (ℓ : ℝ), 0 < ℓ ∧ Isometry a ∧
      a 0 = x ∧ a ℓ = g • y ∧ ℓ = dist x (g • y) ∧
      (∀ d : Γ, ℓ ≤ dist x (d • y)) ∧ InjOn (projection Γ ∘ a) (Icc 0 ℓ) := by
  obtain ⟨g, hg⟩ := exists_nearest_deck Γ y x
  have hne : x ≠ g • y := fun he =>
    hxy ((congrArg (projection Γ) he).trans (projection_smul Γ g y))
  let ℓ := dist x (g • y)
  have hℓ : 0 < ℓ := dist_pos.mpr hne
  obtain ⟨a, ha, hx, hy⟩ := exists_oriented_isometric_line x (g • y) hne
  refine ⟨g, a, ℓ, hℓ, ha, hx, hy, rfl, hg, ?_⟩
  have hNoRepeat {s t : ℝ} (hs : s ∈ Icc 0 ℓ) (ht : t ∈ Icc 0 ℓ)
      (hst : s < t) (he : projection Γ (a s) = projection Γ (a t)) : False := by
    obtain ⟨d, hd⟩ := (projection_eq_iff Γ (a s) (a t)).mp he
    have hLeft : dist (d • x) (a t) = s := by
      calc
        _ = dist (d • x) (d • a s) := by rw [hd]
        _ = dist x (a s) := (isometry_smul ℍ (d : SL(2, ℝ))).dist_eq _ _
        _ = s := by rw [← hx, ha.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hs.1]
    have hRight : dist (a t) (g • y) = ℓ - t := by
      rw [← hy, ha.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
    have hMove : dist (d • x) (g • y) = dist x ((d⁻¹ * g) • y) := by
      calc
        _ = dist (d⁻¹ • (d • x)) (d⁻¹ • (g • y)) :=
          ((isometry_smul ℍ ((d⁻¹ : Γ) : SL(2, ℝ))).dist_eq _ _).symm
        _ = _ := by rw [inv_smul_smul, mul_smul]
    have hMin : ℓ ≤ dist (d • x) (g • y) := hMove.symm ▸ hg (d⁻¹ * g)
    have hUpper := dist_triangle (d • x) (a t) (g • y)
    linarith only [hMin, hUpper, hLeft, hRight, hst]
  intro s hs t ht he
  rcases lt_trichotomy s t with h | h | h
  · exact (hNoRepeat hs ht h he).elim
  · exact h
  · exact (hNoRepeat ht hs h he.symm).elim

end WP.Geometry.HyperbolicModel.OrbitSurface
