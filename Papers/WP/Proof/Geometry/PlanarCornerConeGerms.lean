import Papers.WP.Proof.Geometry.CenterTriangleSectors
import Papers.WP.Proof.Geometry.PositiveConeAngles

noncomputable section
open Set Metric
open WP.Geometry.EuclideanConvexFan WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.CircularSectors WP.Geometry.CenterFans

namespace WP.Geometry.CornerCones

theorem positiveCone_comm (a b : ℂ) : positiveCone a b = positiveCone b a := by
  ext x
  constructor <;> rintro ⟨s, t, hs, ht, hx⟩
  · exact ⟨t, s, ht, hs, by rw [hx]; abel⟩
  · exact ⟨t, s, ht, hs, by rw [hx]; abel⟩

/-- The original accepted Cramer identity gives the cone from its two true halfplanes. -/
theorem mem_positiveCone_of_cross_nonneg (a b x : ℂ) (hab : 0 < cross a b)
    (hax : 0 ≤ cross a x) (hxb : 0 ≤ cross x b) : x ∈ positiveCone a b :=
  ⟨cross x b / cross a b, cross a x / cross a b,
    div_nonneg hxb hab.le, div_nonneg hax hab.le, cross_positive_cone_identity a x b hab.ne'⟩

/-- For two independent actual directions, a true neighborhood in their positive cone
is exactly the corresponding real triangle. No local cone equality is assumed. -/
theorem exists_triangle_cone_radius (c a b : ℂ) (hab : cross (a - c) (b - c) ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball c r,
      x - c ∈ positiveCone (a - c) (b - c) ↔ x ∈ centerTriangle c a b := by
  let u := a - c
  let v := b - c
  let D := cross u v
  let L : ℂ →L[ℝ] ℝ := D⁻¹ • (crossCLM u - crossCLM v)
  have hLu : L u = 1 := by
    change D⁻¹ * (cross u u - cross v u) = 1
    rw [EuclideanConvexFan.cross_self, EuclideanConvexFan.cross_swap]
    simp only [zero_sub, neg_neg]
    exact inv_mul_cancel₀ hab
  have hLv : L v = 1 := by
    change D⁻¹ * (cross u v - cross v v) = 1
    rw [EuclideanConvexFan.cross_self, sub_zero]
    exact inv_mul_cancel₀ hab
  let U : Set ℂ := {x | L (x - c) < 1}
  have hU : IsOpen U := isOpen_lt (L.continuous.comp (continuous_id.sub continuous_const))
    continuous_const
  have hc : c ∈ U := by simp [U]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hc)
  refine ⟨r, hr, ?_⟩
  intro x hx
  constructor
  · rintro ⟨s, t, hs, ht, hrep⟩
    have hcoeff : L (x - c) = s + t := by
      rw [hrep, map_add, map_smul, map_smul, hLu, hLv]
      simp only [smul_eq_mul, mul_one]
    have hsum : s + t ≤ 1 := by
      have hh : L (x - c) < 1 := hball hx
      rw [hcoeff] at hh
      exact hh.le
    have he : (1 - s - t) • c + s • a + t • b = x := by
      calc
        (1 - s - t) • c + s • a + t • b = c + (s • (a - c) + t • (b - c)) := by
          rw [smul_sub, smul_sub, sub_smul, sub_smul, one_smul]
          abel
        _ = c + (x - c) := by rw [← hrep]
        _ = x := by abel
    rw [← he]
    exact mem_triangle_of_weights c a b s t hs ht hsum
  · exact centerTriangle_direction_cone c a b x

end WP.Geometry.CornerCones
