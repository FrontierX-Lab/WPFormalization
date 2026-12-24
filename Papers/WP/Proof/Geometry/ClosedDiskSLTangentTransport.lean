import Papers.WP.Proof.Geometry.ClosedKleinInverseTangent
import Papers.WP.Proof.Geometry.IdealEndpointNormalizer

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Filter

namespace WP.Geometry.HyperbolicGaussBonnet

theorem slKleinDenom_idealColumn (S : SL(2, ℝ)) (x y : ℝ) (hxy : 0 < x ^ 2 + y ^ 2) :
    kleinActionDenom (Matrix.SpecialLinearGroup.mapGL ℝ S) (idealColumn x y) =
      2 * ((S 0 0 * x + S 0 1 * y) ^ 2 + (S 1 0 * x + S 1 1 * y) ^ 2) /
        (x ^ 2 + y ^ 2) := by
  have hs (i j : Fin 2) : (Matrix.SpecialLinearGroup.mapGL ℝ S) i j = S i j := by
    change (algebraMap ℝ ℝ) (S i j) = S i j
    simp
  simp only [kleinActionDenom, idealColumn, hs]
  field_simp
  ring

/-- Genuine denominator positivity on the whole actual closed Klein disk, including ideal
endpoints, from real nonzero boundary columns and determinant-one matrix invertibility. -/
theorem slKleinDenom_pos_closedDisk (S : SL(2, ℝ)) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    0 < kleinActionDenom (Matrix.SpecialLinearGroup.mapGL ℝ S) w := by
  by_cases hi : ‖w‖ < 1
  · exact kleinActionDenom_pos _ w hi
  have he : ‖w‖ = 1 := le_antisymm hw (le_of_not_gt hi)
  rw [← idealColumn_lift w he, slKleinDenom_idealColumn S _ _ (idealLift_normSq_pos w)]
  exact div_pos (mul_pos (by norm_num)
    (idealColumn_image_normSq_pos S _ _ (idealLift_normSq_pos w))) (idealLift_normSq_pos w)

/-- Source-level reuse of the accepted fractional chord derivative calculation, with no
legacy finite-triangle import and no endpoint assumed to be an upper-half-plane point. -/
theorem closedDisk_hasDerivAt_fractional_chord (N : ℂ → ℂ) (D : ℂ → ℝ)
    (hN : ∀ x y : ℂ, ∀ a b : ℝ, a + b = 1 →
      N (a • x + b • y) = a • N x + b • N y)
    (hD : ∀ x y : ℂ, ∀ a b : ℝ, a + b = 1 →
      D (a • x + b • y) = a * D x + b * D y)
    (x y : ℂ) (hx : D x ≠ 0) (hy : D y ≠ 0) :
    HasDerivAt (fun t : ℝ => fractionalAffine N D ((1 - t) • x + t • y))
      ((D y / D x) • (fractionalAffine N D y - fractionalAffine N D x)) 0 := by
  have hnx := ((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const (D x)
  have hny := (hasDerivAt_id (0 : ℝ)).mul_const (D y)
  have hden := hnx.add hny
  have hd : (1 - (0 : ℝ)) * D x + 0 * D y ≠ 0 := by simpa using hx
  have ha : HasDerivAt
      (fun t : ℝ => (1 - t) * D x / ((1 - t) * D x + t * D y)) (-D y / D x) 0 := by
    convert hnx.div hden hd using 1
    · rfl
    · simp only [Pi.add_apply, id_eq, sub_zero, zero_mul, add_zero, one_mul, neg_mul]
      field_simp
      ring
  have hb : HasDerivAt
      (fun t : ℝ => t * D y / ((1 - t) * D x + t * D y)) (D y / D x) 0 := by
    convert hny.div hden hd using 1
    · rfl
    · simp only [Pi.add_apply, id_eq, sub_zero, zero_mul, add_zero, one_mul]
      field_simp
  convert (ha.smul_const (fractionalAffine N D x)).add
    (hb.smul_const (fractionalAffine N D y)) using 1
  · funext t
    exact fractionalAffine_combo N D hN hD x y (1 - t) t (by ring) hx hy
  · module

theorem closedDisk_inverseKlein_action (S : SL(2, ℝ)) (w : ℂ) (hw : ‖w‖ < 1) :
    inverseKlein (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) w) =
      ((Matrix.SpecialLinearGroup.mapGL ℝ S •
        UpperHalfPlane.ofComplex (inverseKlein w) : ℍ) : ℂ) := by
  let z : ℍ := ⟨inverseKlein w, inverseKlein_im_pos w hw⟩
  have hz : UpperHalfPlane.ofComplex (inverseKlein w) = z :=
    UpperHalfPlane.ofComplex_apply_of_im_pos (inverseKlein_im_pos w hw)
  rw [hz, ← klein_inverseKlein w hw, kleinAction_klein, inverseKlein_klein]

/-- True inverse-Klein chord directions towards finite or ideal closed-disk endpoints
transform by the actual Mobius derivative up to a proved positive denominator ratio. -/
theorem closedKleinTangentMap_smul_endpoint (S : SL(2, ℝ)) (p : ℍ)
    (a : ℂ) (ha : ‖a‖ ≤ 1) :
    closedKleinTangentMap (S • p)
        (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) a - klein (S • p)) =
      (kleinActionDenom (Matrix.SpecialLinearGroup.mapGL ℝ S) (klein p) /
        kleinActionDenom (Matrix.SpecialLinearGroup.mapGL ℝ S) a) •
        UpperHalfPlane.smulFDeriv (Matrix.SpecialLinearGroup.mapGL ℝ S) (p : ℂ)
          (closedKleinTangentMap p (a - klein p)) := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ S
  let f : ℝ → ℂ := fun t => (1 - t) • klein p + t • a
  have hf : HasDerivAt f (a - klein p) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_sub 1).smul_const (klein p)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const a) using 1
    · rfl
    · simp only [one_smul, neg_smul, sub_eq_add_neg, add_comm]
  have hf0 : f 0 = klein p := by simp [f]
  have hi := hasDerivAt_closedKleinInverse_curve f 0 p _ hf hf0
  have hif : inverseKlein (f 0) = (p : ℂ) := by rw [hf0, inverseKlein_klein]
  have hm := hasDerivAt_slTwoIdealCurve S p (fun t => inverseKlein (f t)) 0 _ hi hif
  have hkc := closedDisk_hasDerivAt_fractional_chord (kleinActionNumer g) (kleinActionDenom g)
    (kleinActionNumer_combo g) (kleinActionDenom_combo g) (klein p) a
    (kleinActionDenom_pos g _ (klein_norm_lt_one p)).ne' (slKleinDenom_pos_closedDisk S a ha).ne'
  change HasDerivAt (fun t => kleinAction g (f t))
    ((kleinActionDenom g a / kleinActionDenom g (klein p)) •
      (kleinAction g a - kleinAction g (klein p))) 0 at hkc
  have hgp : g • p = S • p := rfl
  have hkc' : HasDerivAt (fun t => kleinAction g (f t))
      ((kleinActionDenom g a / kleinActionDenom g (klein p)) •
        (kleinAction g a - klein (S • p))) 0 := by
    simpa only [kleinAction_klein, hgp] using hkc
  have hk := hasDerivAt_closedKleinInverse_curve (fun t => kleinAction g (f t)) 0 (S • p)
    _ hkc' (by rw [hf0, kleinAction_klein]; rfl)
  have hball : ∀ᶠ t in 𝓝 (0 : ℝ), ‖f t‖ < 1 :=
    hf.continuousAt.norm.eventually_lt_const (by simpa only [hf0] using klein_norm_lt_one p)
  have he : (fun t => inverseKlein (kleinAction g (f t))) =ᶠ[𝓝 (0 : ℝ)]
      slTwoIdealCurve S (fun t => inverseKlein (f t)) := by
    filter_upwards [hball] with t ht
    exact closedDisk_inverseKlein_action S (f t) ht
  have hder := (hk.congr_of_eventuallyEq he.symm).unique hm
  rw [map_smul] at hder
  have hdp := (kleinActionDenom_pos g _ (klein_norm_lt_one p)).ne'
  have hda := (slKleinDenom_pos_closedDisk S a ha).ne'
  rw [← hder, smul_smul, div_mul_div_cancel₀ hda, div_self hdp, one_smul]

end WP.Geometry.HyperbolicGaussBonnet
