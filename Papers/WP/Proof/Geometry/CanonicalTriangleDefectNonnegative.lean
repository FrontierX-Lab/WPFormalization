import Papers.WP.Proof.Geometry.CanonicalClosedDiskTriangleArea

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set MeasureTheory
open WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicGaussBonnet

/-- The ordinary real defect formed from the same actual finite/ideal vertex angles. -/
def closedDiskTriangleDefect (p : ℍ) (u v : ℂ) : ℝ :=
  Real.pi - closedDiskVertexAngle (klein p) u v - closedDiskVertexAngle u (klein p) v -
    closedDiskVertexAngle v (klein p) u

/-- The actual geometric inclusion orders the two genuine one-ideal areas. Their already
proved positive real defects permit order reflection through ofReal, before subtraction. -/
theorem finite_vertical_real_defect_nonneg (p q r : ℍ) (hp : p.re = 0) (hq : q.re = 0)
    (hh : p.im < q.im) (hr : r.re ≠ 0) :
    0 ≤ Real.pi - canonicalKleinAngle p (klein q) (klein r) -
      canonicalKleinAngle q (klein p) (klein r) - canonicalKleinAngle r (klein p) (klein q) := by
  have hpr : p.re ≠ r.re := by rw [hp]; exact Ne.symm hr
  have hqr : q.re ≠ r.re := by rw [hq]; exact Ne.symm hr
  have hle : volume (oneIdealTriangle Complex.I q r) ≤ volume (oneIdealTriangle Complex.I p r) := by
    rw [finite_vertical_volume_split p q r hp hq hh hr]
    exact le_add_of_nonneg_left bot_le
  rw [volume_oneIdealTriangle_infinity q r hqr, volume_oneIdealTriangle_infinity p r hpr] at hle
  have hb := (oneIdeal_infinity_defect_pos p r hpr).le
  have hreal := (ENNReal.ofReal_le_ofReal_iff hb).mp hle
  have ha := finite_split_canonical_angles p q r (finite_vertical_klein_between p q hp hq hh)
    (by intro he; exact hqr (congrArg UpperHalfPlane.re he))
  linarith [ha.1, ha.2.1, ha.2.2]

theorem finite_real_defect_nonneg (p q r : ℍ)
    (hnd : orient (klein p) (klein q) (klein r) ≠ 0) :
    0 ≤ Real.pi - canonicalKleinAngle p (klein q) (klein r) -
      canonicalKleinAngle q (klein p) (klein r) - canonicalKleinAngle r (klein p) (klein q) := by
  obtain ⟨S, a, b, ha, hb, hab, he, hr⟩ := canonical_finite_vertical_frame p q r hnd
  have hs (z : ℍ) : Matrix.SpecialLinearGroup.mapGL ℝ S • z = S • z := rfl
  have hA := canonicalKleinAngle_smul S p (klein q) (klein r)
    (klein_norm_lt_one q).le (klein_norm_lt_one r).le
  have hB := canonicalKleinAngle_smul S q (klein p) (klein r)
    (klein_norm_lt_one p).le (klein_norm_lt_one r).le
  have hC := canonicalKleinAngle_smul S r (klein p) (klein q)
    (klein_norm_lt_one p).le (klein_norm_lt_one q).le
  simp only [kleinAction_klein, hs] at hA hB hC
  rw [← hA, ← hB, ← hC]
  rcases he with he | he
  · rw [he.1, he.2]
    exact finite_vertical_real_defect_nonneg a b (S • r) ha hb hab hr
  · rw [he.1, he.2, canonicalKleinAngle_swap (S • r) (klein b) (klein a)]
    have h := finite_vertical_real_defect_nonneg a b (S • r) ha hb hab hr
    linarith

theorem oneIdeal_real_defect_pos (u : ℂ) (hu : ‖u‖ = 1) (p q : ℍ)
    (hnd : orient u (klein p) (klein q) ≠ 0) :
    0 < Real.pi - canonicalKleinAngle p (klein q) u - canonicalKleinAngle q (klein p) u := by
  obtain ⟨T, hI, hne⟩ := exists_oneIdeal_infinity_frame u hu p q hnd
  have hs (z : ℍ) : Matrix.SpecialLinearGroup.mapGL ℝ T • z = T • z := rfl
  have hp := canonicalKleinAngle_smul T p (klein q) u (klein_norm_lt_one q).le hu.le
  have hq := canonicalKleinAngle_smul T q (klein p) u (klein_norm_lt_one p).le hu.le
  simp only [kleinAction_klein, hs, hI] at hp hq
  rw [← hp, ← hq]
  exact oneIdeal_infinity_defect_pos (T • p) (T • q) hne

/-- All three genuine geometric cases have nonnegative real defects. This is not inferred
from the area=ofReal(defect) equality, which alone would not imply the claim. -/
theorem closedDiskTriangleDefect_nonneg (p : ℍ) (u v : ℂ)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hnd : orient (klein p) u v ≠ 0) :
    0 ≤ closedDiskTriangleDefect p u v := by
  unfold closedDiskTriangleDefect
  rw [closedDiskVertexAngle_klein]
  by_cases huf : ‖u‖ < 1
  · let q := kleinHomeomorph.symm ⟨u, by simpa only [Metric.mem_ball, dist_zero_right] using huf⟩
    have hq : klein q = u := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)
    by_cases hvf : ‖v‖ < 1
    · let r := kleinHomeomorph.symm ⟨v, by simpa only [Metric.mem_ball, dist_zero_right] using hvf⟩
      have hr : klein r = v := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)
      rw [← hq, ← hr, closedDiskVertexAngle_klein, closedDiskVertexAngle_klein]
      exact finite_real_defect_nonneg p q r (by simpa only [hq, hr] using hnd)
    · have hv1 : ‖v‖ = 1 := le_antisymm hv (le_of_not_gt hvf)
      rw [← hq, closedDiskVertexAngle_klein, closedDiskVertexAngle_ideal v _ _ hv1, sub_zero]
      exact (oneIdeal_real_defect_pos v hv1 p q (by
        intro hz
        apply hnd
        rw [← hq, orient_cyclic, orient_cyclic]
        exact hz)).le
  · have hu1 : ‖u‖ = 1 := le_antisymm hu (le_of_not_gt huf)
    rw [closedDiskVertexAngle_ideal u _ _ hu1, sub_zero]
    by_cases hvf : ‖v‖ < 1
    · let q := kleinHomeomorph.symm ⟨v, by simpa only [Metric.mem_ball, dist_zero_right] using hvf⟩
      have hq : klein q = v := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)
      rw [← hq, closedDiskVertexAngle_klein, canonicalKleinAngle_swap p u (klein q)]
      exact (oneIdeal_real_defect_pos u hu1 p q (by
        intro hz
        apply hnd
        rw [← hq, orient_reverse]
        exact neg_eq_zero.mpr hz)).le
    · have hv1 : ‖v‖ = 1 := le_antisymm hv (le_of_not_gt hvf)
      rw [closedDiskVertexAngle_ideal v _ _ hv1, sub_zero]
      have h := canonical_twoIdeal_angle_mem p u v hu1 hv1 (by rwa [orient_cyclic] at hnd)
      linarith [h.2]

end WP.Geometry.HyperbolicGaussBonnet
