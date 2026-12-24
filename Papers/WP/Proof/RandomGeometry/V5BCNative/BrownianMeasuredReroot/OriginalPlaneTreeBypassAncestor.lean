import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeBypassOuter

/-! A low ancestor determines two distinct corners surrounding every deep record. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m K R G : ℕ} {D cap level : ℤ}

theorem outer_original (hm : 0 < m) (q : PlaneLabelledTree m)
    (ha : Ascent K R D (wallPattern K R (G + 2)) 0 (originalPlaneSpatialTree q))
    (hR : 2 ≤ R) (hG : 0 < G) (hh : cap ≤ band K R)
    (hn : ¬Blocked (originalPlaneLabelledTreeContour hm q).contour
      (originalPlaneSpatialContour (originalPlaneSpatialTree q) 0).length
      (-3 * band K R) cap (G * (R / 2))) :
    Outer (originalPlaneLabelledTreeContour hm q).contour
      (originalPlaneSpatialContour (originalPlaneSpatialTree q) 0).length
      (-((K : ℤ) * R)) cap := by
  have ht := (tracks_contour hm q).region cap
  rw [Nat.zero_add, original_size, ← originalPlaneSpatialContour_duration q] at ht
  apply ascent_outer ha hR hG hh hn ht (reads_contour hm q)
  rw [Nat.zero_add, original_size, ← originalPlaneSpatialContour_duration q]
  exact fun j hj _ => ⟨Nat.zero_le _, hj⟩

theorem Outer.around {c : FiniteLabelledContour V n} (h : Outer c.contour n level cap)
    {i : Fin n} (hi : z c i ≤ level) (hh : cap < z c (start c)) :
    ∃ a b : Fin n, a < i ∧ i < b ∧ c.vertex a = c.vertex b ∧ z c a ≤ cap ∧
      ∀ j ≥ b, z c i < z c j := by
  obtain ⟨A, B, _, hB, he, hx, hj⟩ := h
  obtain ⟨h₁, h₂⟩ := hj i.val i.isLt.le ((z_eq c i).trans_le hi)
  have hbn : B < n := by
    apply lt_of_le_of_ne hB
    intro h₀
    have hv : c.contour.corner (0 + n) = c.contour.corner 0 := c.contour.periodic 0
    rw [Nat.zero_add] at hv
    rw [he, h₀, hv] at hx
    exact hh.not_ge ((z_eq c (start c)).symm.trans_le hx)
  let a : Fin n := ⟨A, h₁.trans i.isLt⟩
  let b : Fin n := ⟨B, hbn⟩
  refine ⟨a, b, h₁, h₂, ?_, (z_eq c a).symm.trans_le hx, ?_⟩
  · rw [← c.contour_corner_fin, ← c.contour_corner_fin]
    exact he
  intro j hj'
  exact lt_of_not_ge fun hn => (hj j.val j.isLt.le ((z_eq c j).trans_le (hn.trans hi))).2.not_ge
    hj'

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
