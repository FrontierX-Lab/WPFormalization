import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalRadial

/-! Radius in the initial frame orders disjoint boundary shadows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods


theorem excess_crossing (s : ℝ) (A : SL(2, ℝ)) {T : ℝ}
    (h : 0 < excess s (A • fermiPoint 0 s) * excess s (A • fermiPoint T s))
    {u : ℝ} (hu : 0 ≤ u) (ht : u ≤ T) : excess s (A • fermiPoint u s) ≠ 0 := by
  obtain ⟨a,b,d,hp,he⟩ := excess_fraction s A
  intro he'
  have hz := he u
  rw [he', zero_mul] at hz
  have hh := mul_pos h (mul_pos (hp 0) (hp T))
  rw [mul_mul_mul_comm, he, he, show a = -(b * (fermiPoint u s).re) from by linarith] at hh
  have heq (w : ℝ) : -(b * (fermiPoint u s).re) + b * w = b * (w - (fermiPoint u s).re) := by
    ring
  rw [heq, heq, mul_mul_mul_comm, ← sq] at hh
  have h₀ := sub_nonpos.mpr ((re_strict s).monotone hu)
  have h₁ := sub_nonneg.mpr ((re_strict s).monotone ht)
  exact hh.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (mul_nonpos_of_nonpos_of_nonneg h₀ h₁))

def sideValue (s : ℝ) (z : ℍ) := excess s ((wallFrame U o ho i)⁻¹ • z)

theorem side_cont (s : ℝ) : Continuous (sideValue o ho i s) := by
  unfold sideValue excess
  exact (Complex.continuous_normSq.comp (UpperHalfPlane.continuous_coe.comp
    (isometry_smul ℍ (wallFrame U o ho i)⁻¹).continuous)).sub continuous_const

theorem side_ray (s t r : ℝ) :
    sideValue o ho i s (ray o ho i r t) = Real.exp r ^ 2 - Real.exp s ^ 2 := by
  rw [sideValue, ray, inv_smul_smul, excess_ray]

theorem side_zero (hv : GeodesicallyConvex U) (s : ℝ) {z : ℍ} (hz : z ∈ U) :
    sideValue o ho i s z = 0 ↔ ∃ t, 0 ≤ t ∧ ray o ho i s t = z := by
  constructor
  · obtain ⟨r,t,ht,rfl⟩ := ray_covers o ho i hv z hz
    rw [side_ray,sub_eq_zero]
    intro h
    have he := Real.exp_injective (sq_eq_sq₀ (Real.exp_pos r).le (Real.exp_pos s).le |>.mp h)
    exact ⟨t,ht,by rw [he]⟩
  rintro ⟨t,_,rfl⟩
  rw [side_ray, sub_self]

theorem ray_isometry (s : ℝ) : Isometry (ray o ho i s) := by
  apply Isometry.of_dist_eq
  intro t v
  rw [Real.dist_eq]
  rcases le_total t v with h|h
  · rw [ray_dist o ho i s t v h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  rw [dist_comm,ray_dist o ho i s v t h,abs_of_nonneg (sub_nonneg.mpr h)]

end WP.Geometry.HyperbolicGaps.Normal
