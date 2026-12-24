import Papers.WP.Proof.Geometry.OneIdealNormalization

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise
open Set Metric MeasureTheory
open WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicGaussBonnet

/-- The same original Klein hull region, with one actual ideal and two finite vertices. -/
def oneIdealTriangle (u : ℂ) (p q : ℍ) : Set ℍ :=
  klein ⁻¹' convexHull ℝ {u, klein p, klein q}

theorem oneIdealTriangle_swap (u : ℂ) (p q : ℍ) :
    oneIdealTriangle u p q = oneIdealTriangle u q p := by
  unfold oneIdealTriangle
  rw [Set.pair_comm (klein p) (klein q)]

/-- Exact SL transport of original Klein preimages on the closed disk. An ideal source
cannot map to a finite point, by the already-proved actual norm-one preservation. -/
theorem sl_image_klein_preimage_closedDisk (S : SL(2, ℝ)) (s : Set ℂ)
    (hs : ∀ w ∈ s, ‖w‖ ≤ 1) :
    (fun z : ℍ => S • z) '' (klein ⁻¹' s) =
      klein ⁻¹' (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) '' s) := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ S
  have hact (z : ℍ) : kleinAction g (klein z) = klein (S • z) := by
    rw [kleinAction_klein]
    rfl
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨klein y, hy, hact y⟩
  · rintro ⟨w, hw, hwe⟩
    have hwlt : ‖w‖ < 1 := by
      by_contra hn
      have hwone : ‖w‖ = 1 := le_antisymm (hs w hw) (le_of_not_gt hn)
      have hh := norm_kleinAction_of_norm_one g w
        (slKleinDenom_pos_closedDisk S w (hs w hw)).ne' hwone
      rw [hwe] at hh
      exact (klein_norm_lt_one z).ne hh
    let y := kleinHomeomorph.symm ⟨w, by simpa only [mem_ball, dist_zero_right] using hwlt⟩
    have hy : klein y = w := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)
    refine ⟨y, by simpa only [mem_preimage, hy] using hw, klein_injective ?_⟩
    have hh := hact y
    rw [hy] at hh
    exact hh.symm.trans hwe

theorem oneIdealTriangle_smul (S : SL(2, ℝ)) (u : ℂ) (p q : ℍ) (hu : ‖u‖ = 1) :
    (fun z : ℍ => S • z) '' oneIdealTriangle u p q =
      oneIdealTriangle (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) u) (S • p) (S • q) := by
  let s : Set ℂ := {u, klein p, klein q}
  have hsub : convexHull ℝ s ⊆ closedBall (0 : ℂ) 1 := by
    apply convexHull_min _ (convex_closedBall (0 : ℂ) 1)
    intro w hw
    rcases hw with rfl | rfl | rfl
    · simpa only [mem_closedBall, dist_zero_right, hu] using (le_rfl : (1 : ℝ) ≤ 1)
    · simpa only [mem_closedBall, dist_zero_right] using (klein_norm_lt_one p).le
    · simpa only [mem_closedBall, dist_zero_right] using (klein_norm_lt_one q).le
  have hnorm : ∀ w ∈ convexHull ℝ s, ‖w‖ ≤ 1 := by
    intro w hw
    simpa only [mem_closedBall, dist_zero_right] using hsub hw
  let g := Matrix.SpecialLinearGroup.mapGL ℝ S
  have hh := fractionalAffine_image_convexHull_eq (kleinActionNumer g) (kleinActionDenom g)
    (kleinActionNumer_combo g) (kleinActionDenom_combo g) s
    (fun w hw => slKleinDenom_pos_closedDisk S w (hnorm w hw))
  change kleinAction g '' convexHull ℝ s = convexHull ℝ (kleinAction g '' s) at hh
  rw [oneIdealTriangle, sl_image_klein_preimage_closedDisk S _ hnorm, hh]
  have hs (z : ℍ) : g • z = S • z := rfl
  simp only [s, image_insert_eq, image_singleton, kleinAction_klein, hs, oneIdealTriangle]
  rfl

theorem volume_oneIdealTriangle_smul (S : SL(2, ℝ)) (u : ℂ) (p q : ℍ) (hu : ‖u‖ = 1) :
    volume (oneIdealTriangle (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) u)
      (S • p) (S • q)) = volume (oneIdealTriangle u p q) := by
  rw [← oneIdealTriangle_smul S u p q hu]
  change volume ((Matrix.SpecialLinearGroup.mapGL ℝ S) • oneIdealTriangle u p q) = _
  rw [measure_smul]

theorem volume_oneIdealTriangle_infinity_ordered (p q : ℍ) (hx : p.re < q.re) :
    volume (oneIdealTriangle Complex.I p q) = ENNReal.ofReal
      (Real.pi - canonicalKleinAngle p (klein q) Complex.I -
        canonicalKleinAngle q (klein p) Complex.I) := by
  obtain ⟨c, R, a, b, hR, ha, hb, hab, hp, hq⟩ := exists_oneIdeal_circle_parameters p q hx
  have h := volume_oneIdeal_circle_hull c R a b hR ha hb hab
  dsimp only at h
  rw [hp, hq] at h
  exact h

theorem volume_oneIdealTriangle_infinity (p q : ℍ) (hx : p.re ≠ q.re) :
    volume (oneIdealTriangle Complex.I p q) = ENNReal.ofReal
      (Real.pi - canonicalKleinAngle p (klein q) Complex.I -
        canonicalKleinAngle q (klein p) Complex.I) := by
  rcases hx.lt_or_gt with hx | hx
  · exact volume_oneIdealTriangle_infinity_ordered p q hx
  · rw [oneIdealTriangle_swap, volume_oneIdealTriangle_infinity_ordered q p hx]
    congr 1
    ring

/-- Actual arbitrary one-ideal/two-finite triangle area with the same canonical actual
finite angles; the required normalization and region transport are constructed, not inputs. -/
theorem volume_oneIdealTriangle_canonical (u : ℂ) (hu : ‖u‖ = 1) (p q : ℍ)
    (hnd : orient u (klein p) (klein q) ≠ 0) :
    volume (oneIdealTriangle u p q) = ENNReal.ofReal
      (Real.pi - canonicalKleinAngle p (klein q) u - canonicalKleinAngle q (klein p) u) := by
  obtain ⟨T, hI, hne⟩ := exists_oneIdeal_infinity_frame u hu p q hnd
  have hs (z : ℍ) : Matrix.SpecialLinearGroup.mapGL ℝ T • z = T • z := rfl
  have hp := canonicalKleinAngle_smul T p (klein q) u (klein_norm_lt_one q).le hu.le
  have hq := canonicalKleinAngle_smul T q (klein p) u (klein_norm_lt_one p).le hu.le
  simp only [kleinAction_klein, hs, hI] at hp hq
  have hv := volume_oneIdealTriangle_smul T u p q hu
  rw [hI] at hv
  rw [← hv, volume_oneIdealTriangle_infinity (T • p) (T • q) hne, hp, hq]

/-- Exact same triangle used by a center fan: center p, finite neighbor K(q), ideal neighbor u. -/
theorem canonicalClosedDiskTriangle_eq_oneIdeal (u : ℂ) (p q : ℍ) :
    canonicalClosedDiskTriangle p (klein q) u = oneIdealTriangle u p q := by
  have he : ({klein p, klein q, u} : Set ℂ) = {u, klein p, klein q} := by
    ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  exact congrArg (fun s : Set ℂ => klein ⁻¹' convexHull ℝ s) he

/-- Full one-ideal case of the common actual closed-disk vertex-angle convention.
The ideal vertex contributes0; both finite angles are genuine original inverse-Klein derivatives. -/
theorem volume_canonical_oneIdealTriangle_angle_defect (u : ℂ) (hu : ‖u‖ = 1) (p q : ℍ)
    (hnd : orient u (klein p) (klein q) ≠ 0) :
    volume (canonicalClosedDiskTriangle p (klein q) u) = ENNReal.ofReal
      (Real.pi - closedDiskVertexAngle (klein p) (klein q) u -
        closedDiskVertexAngle (klein q) u (klein p) -
          closedDiskVertexAngle u (klein p) (klein q)) := by
  rw [canonicalClosedDiskTriangle_eq_oneIdeal, closedDiskVertexAngle_klein,
    closedDiskVertexAngle_klein, closedDiskVertexAngle_ideal u _ _ hu, sub_zero,
    canonicalKleinAngle_swap q u (klein p)]
  exact volume_oneIdealTriangle_canonical u hu p q hnd

end WP.Geometry.HyperbolicGaussBonnet
