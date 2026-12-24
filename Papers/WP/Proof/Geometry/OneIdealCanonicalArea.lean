import Papers.WP.Proof.Geometry.OneIdealKleinHull

noncomputable section
open scoped UpperHalfPlane
open Set MeasureTheory InnerProductGeometry

namespace WP.Geometry.HyperbolicGaussBonnet

/-- Source-level reuse of the independently accepted actual finite chord tangent identity,
with narrow current imports and the same explicit inverse-Klein derivative map. -/
theorem oneIdeal_finite_chord_tangent (p q : ℍ) :
    closedKleinTangentMap p (klein q - klein p) = (kleinDenom p / kleinDenom q) •
      (⟨q.re - p.re, ((q.re - p.re) ^ 2 + q.im ^ 2 - p.im ^ 2) / (2 * p.im)⟩ : ℂ) := by
  have hp := (kleinDenom_pos p).ne'
  have hq := (kleinDenom_pos q).ne'
  have hy := p.im_pos.ne'
  apply Complex.ext <;>
    simp only [closedKleinTangentMap, LinearMap.coe_mk, AddHom.coe_mk, klein,
      Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
    dsimp only [kleinDenom] at * <;> field_simp <;> ring

theorem oneIdeal_circle_chord_tangent (p q : ℍ) (c R : ℝ)
    (hp : (p.re - c) ^ 2 + p.im ^ 2 = R ^ 2)
    (hq : (q.re - c) ^ 2 + q.im ^ 2 = R ^ 2) :
    closedKleinTangentMap p (klein q - klein p) =
      (kleinDenom p / kleinDenom q * ((q.re - p.re) / p.im)) •
        (⟨p.im, c - p.re⟩ : ℂ) := by
  have hn : (q.re - p.re) ^ 2 + q.im ^ 2 - p.im ^ 2 =
      2 * (q.re - p.re) * (c - p.re) := by nlinarith
  rw [oneIdeal_finite_chord_tangent]
  have hy := p.im_pos.ne'
  apply Complex.ext <;>
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, hn] <;> field_simp

theorem oneIdeal_circle_deriv_coordinates (c R t : ℝ) (hR : 0 < R)
    (ht : t ∈ Ioo 0 Real.pi) :
    deriv (circleCurve c R) t =
      (⟨-(oneIdealCirclePoint c R t hR ht).im,
        (oneIdealCirclePoint c R t hR ht).re - c⟩ : ℂ) := by
  rw [(hasDerivAt_circleCurve c R t).deriv]
  apply Complex.ext <;>
    simp only [oneIdealCirclePoint, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im,
      circleCurve, circleTangent, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring

/-- Both actual finite canonical angles equal the genuine inward circle/vertical curve
angles of the accepted standard region; all discarded tangent factors are strictly positive. -/
theorem oneIdeal_canonical_circle_angles (c R a b : ℝ) (hR : 0 < R)
    (ha : a ∈ Ioo 0 Real.pi) (hb : b ∈ Ioo 0 Real.pi) (hab : a < b) :
    let p := oneIdealCirclePoint c R b hR hb
    let q := oneIdealCirclePoint c R a hR ha
    canonicalKleinAngle p (klein q) Complex.I = angle Complex.I (-circleTangent b) ∧
      canonicalKleinAngle q (klein p) Complex.I = angle Complex.I (circleTangent a) := by
  let p := oneIdealCirclePoint c R b hR hb
  let q := oneIdealCirclePoint c R a hR ha
  have hp := oneIdealCirclePoint_circle c R b hR hb
  have hq := oneIdealCirclePoint_circle c R a hR ha
  have hx : p.re < q.re := by
    have hc := Real.strictAntiOn_cos ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩ hab
    change c + R * Real.cos b < c + R * Real.cos a
    simpa only [add_comm] using add_lt_add_left (mul_lt_mul_of_pos_left hc hR) c
  have hdp : (⟨p.im, c - p.re⟩ : ℂ) = -deriv (circleCurve c R) b := by
    rw [oneIdeal_circle_deriv_coordinates c R b hR hb]
    apply Complex.ext <;> simp [p]
  have hdq : (⟨q.im, c - q.re⟩ : ℂ) = -deriv (circleCurve c R) a := by
    rw [oneIdeal_circle_deriv_coordinates c R a hR ha]
    apply Complex.ext <;> simp [q]
  have hposp : 0 < kleinDenom p / kleinDenom q * ((q.re - p.re) / p.im) :=
    mul_pos (div_pos (kleinDenom_pos p) (kleinDenom_pos q)) (div_pos (sub_pos.mpr hx) p.im_pos)
  have hposq : 0 < kleinDenom q / kleinDenom p * ((q.re - p.re) / q.im) :=
    mul_pos (div_pos (kleinDenom_pos q) (kleinDenom_pos p)) (div_pos (sub_pos.mpr hx) q.im_pos)
  have hcoef : kleinDenom q / kleinDenom p * ((p.re - q.re) / q.im) =
      -(kleinDenom q / kleinDenom p * ((q.re - p.re) / q.im)) := by ring
  dsimp only
  constructor
  · rw [canonicalKleinAngle_eq, oneIdeal_circle_chord_tangent p q c R hp hq, hdp,
      closedKleinTangentMap_I, angle_smul_left_of_pos _ _ hposp,
      angle_smul_right_of_pos _ _ (div_pos (kleinDenom_pos p) (by positivity)),
      angle_comm, (hasDerivAt_circleCurve c R b).deriv, ← smul_neg,
      angle_smul_right_of_pos _ _ hR]
  · rw [canonicalKleinAngle_eq, oneIdeal_circle_chord_tangent q p c R hq hp, hdq,
      hcoef, neg_smul, smul_neg, neg_neg, closedKleinTangentMap_I,
      angle_smul_left_of_pos _ _ hposq,
      angle_smul_right_of_pos _ _ (div_pos (kleinDenom_pos q) (by positivity)),
      angle_comm, (hasDerivAt_circleCurve c R a).deriv,
      angle_smul_right_of_pos _ _ hR]

/-- Original Poincare area of the actual infinity/finite/finite Klein triangle, reusing
exactly the accepted semi-ideal area and the now-proved canonical angle correspondence. -/
theorem volume_oneIdeal_circle_hull (c R a b : ℝ) (hR : 0 < R)
    (ha : a ∈ Ioo 0 Real.pi) (hb : b ∈ Ioo 0 Real.pi) (hab : a < b) :
    let p := oneIdealCirclePoint c R b hR hb
    let q := oneIdealCirclePoint c R a hR ha
    volume (klein ⁻¹' convexHull ℝ {Complex.I, klein p, klein q}) = ENNReal.ofReal
      (Real.pi - canonicalKleinAngle p (klein q) Complex.I -
        canonicalKleinAngle q (klein p) Complex.I) := by
  dsimp only
  rw [← closedSemiIdealTriangle_eq_klein_hull c R a b hR ha hb hab,
    measure_congr (closedSemiIdealTriangle_ae_eq c R a b hR.le),
    volume_semiIdealTriangle_angle_defect c R a b hR ha.1.le hab.le hb.2.le]
  have h := oneIdeal_canonical_circle_angles c R a b hR ha hb hab
  dsimp only at h
  rw [h.1, h.2]

end WP.Geometry.HyperbolicGaussBonnet
