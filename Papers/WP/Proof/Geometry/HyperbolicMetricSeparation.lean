import Math.Geometry.HyperbolicModel

/-!
# Local separation of translates in the upper half-plane

For a discrete subgroup of `SL(2, ℝ)` acting freely, sufficiently small
hyperbolic balls are metrically separated from every nonidentity translate.
This is a local ingredient for the metric on the actual orbit surface.
-/

noncomputable section

open scoped UpperHalfPlane MatrixGroups Topology
open Metric

namespace WP.Geometry.HyperbolicModel.OrbitSurface

/-- On a sufficiently small ball, a nonidentity translate of one point is
strictly farther from the other point than the original point is. -/
theorem exists_ball_dist_lt_translate (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (z : ℍ) :
    ∃ r > 0, ∀ x ∈ ball z r, ∀ y ∈ ball z r, ∀ γ : Γ,
      γ ≠ 1 → dist x y < dist x (γ • y) := by
  obtain ⟨U, hU, hsep⟩ :=
    ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self Γ z
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨R / 4, by positivity, ?_⟩
  intro x hx y hy γ hγ
  by_contra hdist
  have hle : dist x (γ • y) ≤ dist x y := le_of_not_gt hdist
  have hxR : dist x z < R / 4 := hx
  have hyR : dist y z < R / 4 := hy
  have hyU : y ∈ U := hRU (by change dist y z < R; linarith)
  have hγyU : γ • y ∈ U := by
    apply hRU
    change dist (γ • y) z < R
    have h₁ := dist_triangle (γ • y) x z
    have h₂ := dist_triangle x z y
    rw [dist_comm (γ • y) x] at h₁
    rw [dist_comm z y] at h₂
    linarith
  have hfix : γ • z = z := hsep γ ⟨γ • y, ⟨y, hyU, rfl⟩, hγyU⟩
  exact hγ (IsCancelSMul.eq_one_of_smul hfix)

end WP.Geometry.HyperbolicModel.OrbitSurface
