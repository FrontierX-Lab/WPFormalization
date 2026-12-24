import Papers.WP.Proof.Geometry.FiniteTriangleSplitGeometry
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

noncomputable section
open scoped UpperHalfPlane
open Set MeasureTheory InnerProductGeometry

namespace WP.Geometry.HyperbolicGaussBonnet

/-- Three actual finite angle correspondences for cutting the same one-ideal triangle at
an actual point on its first side. All directions use the identical true inverse derivative. -/
theorem finite_split_canonical_angles (p q r : ℍ)
    (hq : klein q ∈ openSegment ℝ (klein p) Complex.I) (hqr : q ≠ r) :
    canonicalKleinAngle p (klein q) (klein r) = canonicalKleinAngle p (klein r) Complex.I ∧
      canonicalKleinAngle q (klein p) (klein r) = Real.pi -
        canonicalKleinAngle q (klein r) Complex.I ∧
      canonicalKleinAngle r (klein p) Complex.I =
        canonicalKleinAngle r (klein p) (klein q) + canonicalKleinAngle r (klein q) Complex.I := by
  obtain ⟨s, t, hs, ht, hst, he⟩ := hq
  have hpdir : klein q - klein p = t • (Complex.I - klein p) := by
    rw [← he, smul_sub]
    have hc : s • klein p + t • klein p = klein p := by rw [← add_smul, hst, one_smul]
    linear_combination hc
  have hIdir : Complex.I - klein q = s • (Complex.I - klein p) := by
    rw [← he, smul_sub]
    have hc : s • Complex.I + t • Complex.I = Complex.I := by rw [← add_smul, hst, one_smul]
    linear_combination -hc
  have hqdir : klein p - klein q = (-t / s) • (Complex.I - klein q) := by
    rw [hIdir, smul_smul, show -t / s * s = -t by field_simp, neg_smul]
    rw [← hpdir, neg_sub]
  have hrdir : klein q - klein r = s • (klein p - klein r) + t • (Complex.I - klein r) := by
    rw [← he, smul_sub, smul_sub]
    have hc : s • klein r + t • klein r = klein r := by rw [← add_smul, hst, one_smul]
    linear_combination hc
  refine ⟨?_, ?_, ?_⟩
  · rw [canonicalKleinAngle_eq, hpdir, map_smul, angle_smul_left_of_pos _ _ ht,
      canonicalKleinAngle_eq, angle_comm]
  · rw [canonicalKleinAngle_eq, hqdir, map_smul,
      angle_smul_left_of_neg _ _ (div_neg_of_neg_of_pos (neg_neg_of_pos ht) hs),
      angle_neg_left, canonicalKleinAngle_eq, angle_comm]
  · rw [canonicalKleinAngle_eq, canonicalKleinAngle_eq, canonicalKleinAngle_eq]
    have hn : closedKleinTangentMap r (klein q - klein r) ≠ 0 := by
      intro heq
      have hz := closedKleinTangentMap_injective r (heq.trans (map_zero _).symm)
      exact hqr (klein_injective (sub_eq_zero.mp hz))
    apply angle_eq_angle_add_add_angle_add_of_mem_span hn
    rw [Submodule.mem_span_pair]
    refine ⟨⟨s, hs.le⟩, ⟨t, ht.le⟩, ?_⟩
    change s • closedKleinTangentMap r (klein p - klein r) +
      t • closedKleinTangentMap r (Complex.I - klein r) =
        closedKleinTangentMap r (klein q - klein r)
    simpa only [map_add, map_smul] using (congrArg (closedKleinTangentMap r) hrdir).symm

theorem oneIdeal_infinity_defect_pos_ordered (p q : ℍ) (hx : p.re < q.re) :
    0 < Real.pi - canonicalKleinAngle p (klein q) Complex.I -
      canonicalKleinAngle q (klein p) Complex.I := by
  obtain ⟨c, R, a, b, hR, ha, hb, hab, hp, hq⟩ := exists_oneIdeal_circle_parameters p q hx
  have h := oneIdeal_canonical_circle_angles c R a b hR ha hb hab
  dsimp only at h
  rw [hp, hq, angle_vertical_neg_circleTangent _ hb.1.le hb.2.le,
    angle_vertical_circleTangent _ ha.1.le ha.2.le] at h
  rw [h.1, h.2]
  linarith

theorem oneIdeal_infinity_defect_pos (p q : ℍ) (hx : p.re ≠ q.re) :
    0 < Real.pi - canonicalKleinAngle p (klein q) Complex.I -
      canonicalKleinAngle q (klein p) Complex.I := by
  rcases hx.lt_or_gt with hx | hx
  · exact oneIdeal_infinity_defect_pos_ordered p q hx
  · have h := oneIdeal_infinity_defect_pos_ordered q p hx
    linarith

/-- Actual finite vertical-side area. The geometric union/null intersection is proved;
the two one-ideal areas and all three actual finite-angle identifications are then reused. -/
theorem volume_canonical_finite_vertical (p q r : ℍ) (hp : p.re = 0) (hq : q.re = 0)
    (hh : p.im < q.im) (hr : r.re ≠ 0) :
    volume (canonicalClosedDiskTriangle p (klein q) (klein r)) = ENNReal.ofReal
      (Real.pi - canonicalKleinAngle p (klein q) (klein r) -
        canonicalKleinAngle q (klein p) (klein r) - canonicalKleinAngle r (klein p) (klein q)) := by
  have hpr : p.re ≠ r.re := by rw [hp]; exact Ne.symm hr
  have hqr : q.re ≠ r.re := by rw [hq]; exact Ne.symm hr
  have hv := finite_vertical_volume_split p q r hp hq hh hr
  have hsmall : volume (oneIdealTriangle Complex.I q r) ≠ ⊤ := by
    rw [volume_oneIdealTriangle_infinity q r hqr]
    exact ENNReal.ofReal_ne_top
  have he := ENNReal.eq_sub_of_add_eq hsmall hv.symm
  rw [volume_oneIdealTriangle_infinity p r hpr, volume_oneIdealTriangle_infinity q r hqr,
    ← ENNReal.ofReal_sub _ (oneIdeal_infinity_defect_pos q r hqr).le] at he
  rw [he]
  have ha := finite_split_canonical_angles p q r (finite_vertical_klein_between p q hp hq hh)
    (by intro hx; exact hqr (congrArg UpperHalfPlane.re hx))
  congr 1
  linarith [ha.1, ha.2.1, ha.2.2]

end WP.Geometry.HyperbolicGaussBonnet
