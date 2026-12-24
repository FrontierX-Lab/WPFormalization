import Papers.WP.Proof.Local.ConformalWitness.ChordScreen.OppositeRays
import Papers.WP.Proof.Local.ConformalWitness.ChordScreen.ChordFibers

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ChordScreen

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.ConformalWitness.BasedLoops
open WP.V5.Local.ConformalWitness.ChordGerms
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

/-- Equal ACTUAL nonzero radial directions give an actual interior point
of BOTH original Klein chords, with strictly interior original parameters. -/
theorem same_radial_direction_overlap {a b : PSL2}
    (ha : radialVector a ≠ 0) (hb : radialVector b ≠ 0)
    (he : radialDirection a = radialDirection b) :
    ∃ s t : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧
      0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ segment a s = segment b t := by
  let e := min ‖radialVector a‖ ‖radialVector b‖ / 2
  have hna : 0 < ‖radialVector a‖ := norm_pos_iff.mpr ha
  have hnb : 0 < ‖radialVector b‖ := norm_pos_iff.mpr hb
  have hep : 0 < e := by dsimp only [e]; positivity
  have hea : e < ‖radialVector a‖ := by
    have h := min_le_left ‖radialVector a‖ ‖radialVector b‖
    dsimp only [e]
    linarith
  have heb : e < ‖radialVector b‖ := by
    have h := min_le_right ‖radialVector a‖ ‖radialVector b‖
    dsimp only [e]
    linarith
  have hsp : 0 < e / ‖radialVector a‖ := div_pos hep hna
  have htp : 0 < e / ‖radialVector b‖ := div_pos hep hnb
  have hs1 : e / ‖radialVector a‖ < 1 := (div_lt_one hna).mpr hea
  have ht1 : e / ‖radialVector b‖ < 1 := (div_lt_one hnb).mpr heb
  let s : unitInterval := ⟨e / ‖radialVector a‖, hsp.le, hs1.le⟩
  let t : unitInterval := ⟨e / ‖radialVector b‖, htp.le, ht1.le⟩
  refine ⟨s, t, hsp, hs1, htp, ht1, ?_⟩
  apply klein_injective
  have hkI : klein UpperHalfPlane.I = 0 := by
    apply Complex.ext <;> norm_num [klein, kleinDenom]
  simp only [BasedLoops.segment, klein_kleinSegment, hkI, smul_zero, zero_add]
  change (e / ‖radialVector a‖) • radialVector a = (e / ‖radialVector b‖) • radialVector b
  calc
    _ = e • radialDirection a := by rw [radialDirection, smul_smul, div_eq_mul_inv]
    _ = e • radialDirection b := congrArg (fun z : ℂ => e • z) he
    _ = _ := by rw [radialDirection, smul_smul, div_eq_mul_inv]

/-- The actual all-parameter cross fibers exclude equal radial directions. -/
theorem cross_fibers_direction_ne (Gamma : SurfaceGroup) {a b : PSL2}
    (ha : radialVector a ≠ 0) (hb : radialVector b ≠ 0)
    (hc : parameterFibers Gamma crossAllowed a b) : radialDirection a ≠ radialDirection b := by
  intro he
  obtain ⟨s, t, hs, hs1, _, _, hst⟩ := same_radial_direction_overlap ha hb he
  have h := (hc s t (congrArg (projection Gamma) hst)).1
  rcases h with h | h
  · have hh := congrArg (fun x : unitInterval => (x : ℝ)) h
    exact hs.ne' hh
  · have hh := congrArg (fun x : unitInterval => (x : ℝ)) h
    exact hs1.ne hh

/-- The inverse endpoint is checked through the SAME actual group element
and the original inverse-tail image, not an assumed inverse parametrization. -/
theorem cross_fibers_inverse_direction_ne (Gamma : SurfaceGroup) {a b : PSL2}
    (hbG : b ∈ Gamma.val.group) (ha : radialVector a ≠ 0) (hb : radialVector b⁻¹ ≠ 0)
    (hc : parameterFibers Gamma crossAllowed a b) : radialDirection a ≠ radialDirection b⁻¹ := by
  intro he
  obtain ⟨s, t, hs, hs1, _, _, hst⟩ := same_radial_direction_overlap ha hb he
  obtain ⟨w, ⟨q, rfl⟩, hq⟩ := (inverse_tail_range b).symm.subset (mem_range_self t)
  have hproj : projectedSegment Gamma a s = projectedSegment Gamma b q := by
    change projection Gamma (segment a s) = projection Gamma (segment b q)
    rw [hst, ← hq]
    exact projection_smul Gamma ⟨b⁻¹, Gamma.val.group.inv_mem hbG⟩ _
  have h := (hc s q hproj).1
  rcases h with h | h
  · have hh := congrArg (fun x : unitInterval => (x : ℝ)) h
    exact hs.ne' hh
  · have hh := congrArg (fun x : unitInterval => (x : ℝ)) h
    exact hs1.ne hh

/-- Real determinant zero is proved to mean actual real collinearity. -/
theorem complexCross_zero_real_smul {v w : ℂ} (hv : v ≠ 0) (he : complexCross v w = 0) :
    ∃ k : ℝ, w = k • v := by
  have hnum : w.im * v.re - w.re * v.im = 0 := by dsimp only [complexCross] at he; linarith
  have him : (w / v).im = 0 := by rw [Complex.div_im, ← sub_div, hnum, zero_div]
  have hreal : ((w / v).re : ℂ) = w / v := by
    apply Complex.ext
    · rfl
    · exact him.symm
  refine ⟨(w / v).re, ?_⟩
  rw [Complex.real_smul, hreal, div_mul_cancel₀ _ hv]

/-- The strict four-ray test is derived from the actual cross fibers and
opposite inverse rays of the SAME two elements. No orientation prior. -/
theorem alternatingRays_of_opposite (Gamma : SurfaceGroup) (a b : PSL2)
    (hbG : b ∈ Gamma.val.group)
    (ha : radialVector a ≠ 0) (hai : radialVector a⁻¹ ≠ 0)
    (hb : radialVector b ≠ 0) (hbi : radialVector b⁻¹ ≠ 0)
    (hopA : radialDirection a⁻¹ = -radialDirection a)
    (hopB : radialDirection b⁻¹ = -radialDirection b)
    (hc : parameterFibers Gamma crossAllowed a b) :
    alternatingRays ![a, b] := by
  have hdet : complexCross (radialDirection a) (radialDirection b) ≠ 0 := by
    intro hz
    have hna := radialDirection_norm ha
    have hnb := radialDirection_norm hb
    have hnv : radialDirection a ≠ 0 := by intro h; rw [h, norm_zero] at hna; norm_num at hna
    obtain ⟨k, hk⟩ := complexCross_zero_real_smul hnv hz
    have habs : |k| = 1 := by
      have hn := congrArg norm hk
      simpa only [hnb, norm_smul, Real.norm_eq_abs, hna, mul_one] using hn.symm
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp habs with hk1 | hkm
    · have hh : radialDirection a = radialDirection b := by simpa only [hk1, one_smul] using hk.symm
      exact cross_fibers_direction_ne Gamma ha hb hc hh
    · have hh : radialDirection a = radialDirection b⁻¹ := by
        rw [hopB, hk, hkm, neg_one_smul, neg_neg]
      exact cross_fibers_inverse_direction_ne Gamma hbG ha hbi hc hh
  refine ⟨ha, hai, hb, hbi, ?_⟩
  change complexCross (radialDirection a⁻¹ - radialDirection a)
      (radialDirection b - radialDirection a) *
    complexCross (radialDirection a⁻¹ - radialDirection a)
      (radialDirection b⁻¹ - radialDirection a) < 0
  rw [hopA, hopB]
  have hid : complexCross (-radialDirection a - radialDirection a)
      (radialDirection b - radialDirection a) *
      complexCross (-radialDirection a - radialDirection a)
        (-radialDirection b - radialDirection a) =
      -4 * (complexCross (radialDirection a) (radialDirection b)) ^ 2 := by
    simp only [complexCross, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im]
    ring
  rw [hid]
  nlinarith [sq_pos_of_ne_zero hdet]

end WP.V5.Local.ConformalWitness.ChordScreen
