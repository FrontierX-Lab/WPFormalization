import Papers.WP.Proof.Geometry.FiniteTriangleCanonicalAngles

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise
open Set Metric MeasureTheory
open WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicGaussBonnet

theorem canonicalTriangle_finite_swap (p q r : ℍ) :
    canonicalClosedDiskTriangle p (klein q) (klein r) =
      canonicalClosedDiskTriangle q (klein p) (klein r) := by
  exact congrArg (fun s : Set ℂ => klein ⁻¹' s) (finite_hull_swap (klein p) (klein q) (klein r))

theorem canonicalTriangle_endpoint_swap (p : ℍ) (u v : ℂ) :
    canonicalClosedDiskTriangle p u v = canonicalClosedDiskTriangle p v u := by
  unfold canonicalClosedDiskTriangle
  rw [Set.pair_comm u v]

theorem canonicalTriangle_finite_smul (S : SL(2, ℝ)) (p q r : ℍ) :
    (fun z : ℍ => S • z) '' canonicalClosedDiskTriangle p (klein q) (klein r) =
      canonicalClosedDiskTriangle (S • p) (klein (S • q)) (klein (S • r)) := by
  let s : Set ℂ := {klein p, klein q, klein r}
  have hs : s ⊆ ball (0 : ℂ) 1 := by
    intro w hw
    rcases hw with rfl | rfl | rfl
    all_goals simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one _
  have hc : convexHull ℝ s ⊆ ball (0 : ℂ) 1 := convexHull_min hs (convex_ball _ _)
  have hnorm : ∀ w ∈ convexHull ℝ s, ‖w‖ ≤ 1 := by
    intro w hw
    exact (by simpa only [mem_ball, dist_zero_right] using hc hw : ‖w‖ < 1).le
  let g := Matrix.SpecialLinearGroup.mapGL ℝ S
  have hh := kleinAction_image_convexHull g s hs
  rw [canonicalClosedDiskTriangle, sl_image_klein_preimage_closedDisk S _ hnorm, hh]
  have ha (z : ℍ) : g • z = S • z := rfl
  simp only [s, image_insert_eq, image_singleton, kleinAction_klein, ha,
    canonicalClosedDiskTriangle]

theorem volume_canonicalTriangle_finite_smul (S : SL(2, ℝ)) (p q r : ℍ) :
    volume (canonicalClosedDiskTriangle (S • p) (klein (S • q)) (klein (S • r))) =
      volume (canonicalClosedDiskTriangle p (klein q) (klein r)) := by
  rw [← canonicalTriangle_finite_smul S p q r]
  change volume ((Matrix.SpecialLinearGroup.mapGL ℝ S) •
    canonicalClosedDiskTriangle p (klein q) (klein r)) = _
  rw [measure_smul]

/-- Every original finite nondegenerate triangle, with the same three true canonical
inverse-Klein angles. The constructed SL frame and both finite-vertex orders are covered. -/
theorem volume_canonical_finiteTriangle (p q r : ℍ)
    (hnd : orient (klein p) (klein q) (klein r) ≠ 0) :
    volume (canonicalClosedDiskTriangle p (klein q) (klein r)) = ENNReal.ofReal
      (Real.pi - canonicalKleinAngle p (klein q) (klein r) -
        canonicalKleinAngle q (klein p) (klein r) - canonicalKleinAngle r (klein p) (klein q)) := by
  obtain ⟨S, a, b, ha, hb, hab, he, hr⟩ := canonical_finite_vertical_frame p q r hnd
  have hs (z : ℍ) : Matrix.SpecialLinearGroup.mapGL ℝ S • z = S • z := rfl
  have hA := canonicalKleinAngle_smul S p (klein q) (klein r)
    (klein_norm_lt_one q).le (klein_norm_lt_one r).le
  have hB := canonicalKleinAngle_smul S q (klein p) (klein r)
    (klein_norm_lt_one p).le (klein_norm_lt_one r).le
  have hC := canonicalKleinAngle_smul S r (klein p) (klein q)
    (klein_norm_lt_one p).le (klein_norm_lt_one q).le
  simp only [kleinAction_klein, hs] at hA hB hC
  rw [← volume_canonicalTriangle_finite_smul S p q r, ← hA, ← hB, ← hC]
  rcases he with he | he
  · rw [he.1, he.2]
    exact volume_canonical_finite_vertical a b (S • r) ha hb hab hr
  · rw [he.1, he.2, canonicalTriangle_finite_swap b a (S • r),
      volume_canonical_finite_vertical a b (S • r) ha hb hab hr,
      canonicalKleinAngle_swap (S • r) (klein b) (klein a)]
    congr 1
    ring

/-- One genuine finite center and any two nondegenerate actual closed-disk endpoints.
All-finite, one-ideal and two-ideal cases use their proved original areas and the same angle
convention. Ideal angles are explicitly0, rather than an unproved boundary limit. -/
theorem volume_canonicalClosedDiskTriangle_angle_defect (p : ℍ) (u v : ℂ)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hnd : orient (klein p) u v ≠ 0) :
    volume (canonicalClosedDiskTriangle p u v) = ENNReal.ofReal
      (Real.pi - closedDiskVertexAngle (klein p) u v - closedDiskVertexAngle u (klein p) v -
        closedDiskVertexAngle v (klein p) u) := by
  rw [closedDiskVertexAngle_klein]
  by_cases huf : ‖u‖ < 1
  · let q := kleinHomeomorph.symm ⟨u, by simpa only [mem_ball, dist_zero_right] using huf⟩
    have hq : klein q = u := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)
    by_cases hvf : ‖v‖ < 1
    · let r := kleinHomeomorph.symm ⟨v, by simpa only [mem_ball, dist_zero_right] using hvf⟩
      have hr : klein r = v := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)
      rw [← hq, ← hr, closedDiskVertexAngle_klein, closedDiskVertexAngle_klein]
      exact volume_canonical_finiteTriangle p q r (by simpa only [hq, hr] using hnd)
    · have hv1 : ‖v‖ = 1 := le_antisymm hv (le_of_not_gt hvf)
      rw [← hq, closedDiskVertexAngle_klein, closedDiskVertexAngle_ideal v _ _ hv1, sub_zero,
        canonicalClosedDiskTriangle_eq_oneIdeal]
      exact volume_oneIdealTriangle_canonical v hv1 p q (by
        intro hz
        apply hnd
        rw [← hq, orient_cyclic, orient_cyclic]
        exact hz)
  · have hu1 : ‖u‖ = 1 := le_antisymm hu (le_of_not_gt huf)
    rw [closedDiskVertexAngle_ideal u _ _ hu1, sub_zero]
    by_cases hvf : ‖v‖ < 1
    · let q := kleinHomeomorph.symm ⟨v, by simpa only [mem_ball, dist_zero_right] using hvf⟩
      have hq : klein q = v := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)
      rw [← hq, closedDiskVertexAngle_klein, canonicalTriangle_endpoint_swap,
        canonicalClosedDiskTriangle_eq_oneIdeal, canonicalKleinAngle_swap p u (klein q)]
      exact volume_oneIdealTriangle_canonical u hu1 p q (by
        intro hz
        have he : orient (klein p) u v = 0 := by
          rw [← hq, orient_reverse]
          exact neg_eq_zero.mpr hz
        exact hnd he)
    · have hv1 : ‖v‖ = 1 := le_antisymm hv (le_of_not_gt hvf)
      rw [closedDiskVertexAngle_ideal v _ _ hv1, sub_zero]
      exact volume_canonical_twoIdealTriangle p u v hu1 hv1 (by
        rwa [orient_cyclic] at hnd)

end WP.Geometry.HyperbolicGaussBonnet
