import Papers.WP.Proof.Geometry.ConvexPolygonFanAngles

noncomputable section
open Set InnerProductGeometry
open WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicGaussBonnet

/-- Ordinary Euclidean triangle angles after an actual injective real linear map.
This auxiliary map is the same at all three vertices, with no conformal-angle assumption. -/
theorem centerMap_triangle_angles (L : ℂ →ₗ[ℝ] ℂ) (hL : Function.Injective L)
    (a b c : ℂ) (hab : a ≠ b) :
    angle (L (b - a)) (L (c - a)) + angle (L (a - b)) (L (c - b)) +
      angle (L (a - c)) (L (b - c)) = Real.pi := by
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (L c)
    (show L b ≠ L a from fun he => hab (hL he).symm)
  change angle (L a - L b) (L c - L b) + angle (L b - L c) (L a - L c) +
    angle (L c - L a) (L b - L a) = Real.pi at h
  simp only [← map_sub] at h
  rw [angle_comm (L (b - c)) (L (a - c)), angle_comm (L (c - a)) (L (b - a))] at h
  linarith

/-- The accepted vertex-rooted Euclidean fan computes the cyclic polygon angle sum
under one actual injective linear map, without any principal-argument order claim. -/
theorem centerMap_polygon_angles {m : ℕ} (p : Fin (m + 3) → ℂ) (hp : StrictConvexCycle p)
    (L : ℂ →ₗ[ℝ] ℂ) (hL : Function.Injective L) :
    ∑ i, angle (L (p ((finRotate (m + 3)).symm i) - p i))
      (L (p (finRotate (m + 3) i) - p i)) = ((m + 1 : ℕ) : ℝ) * Real.pi := by
  have hi (i : Fin (m + 1)) :
      mappedFanAngleA p (fun _ => L) i + mappedFanAngleB p (fun _ => L) i +
        mappedFanAngleC p (fun _ => L) i = Real.pi := by
    apply centerMap_triangle_angles L hL (p 0) (p i.castSucc.succ) (p i.succ.succ)
    intro he
    have hh := fan_orientation_pos hp i
    rw [he] at hh
    simp [orient] at hh
  have hsum : mappedPolygonAngleSum p (fun _ => L) = ((m + 1 : ℕ) : ℝ) * Real.pi := by
    rw [← sum_mapped_fan_angles hp (fun _ => L) (fun _ => hL)]
    simp_rw [hi]
    simp
  rw [mappedPolygonAngleSum_eq_sum_cyclic] at hsum
  exact hsum

end WP.Geometry.HyperbolicGaussBonnet
