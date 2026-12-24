import Papers.WP.Proof.Geometry.CanonicalOneIdealTriangleArea

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set
open WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicGaussBonnet
open HyperbolicModel.Axial HyperbolicCollar

/-- Actual circle construction from the accepted one-ideal parameter producer. -/
theorem finite_pair_real_circle (p q : ℍ) (hx : p.re ≠ q.re) :
    ∃ c R : ℝ, 0 < R ∧ (p.re - c) ^ 2 + p.im ^ 2 = R ^ 2 ∧
      (q.re - c) ^ 2 + q.im ^ 2 = R ^ 2 := by
  rcases hx.lt_or_gt with hx | hx
  · obtain ⟨c, R, a, b, hR, ha, hb, _, hp, hq⟩ := exists_oneIdeal_circle_parameters p q hx
    refine ⟨c, R, hR, ?_, ?_⟩
    · rw [← hp]; exact oneIdealCirclePoint_circle c R b hR hb
    · rw [← hq]; exact oneIdealCirclePoint_circle c R a hR ha
  · obtain ⟨c, R, a, b, hR, ha, hb, _, hq, hp⟩ := exists_oneIdeal_circle_parameters q p hx
    refine ⟨c, R, hR, ?_, ?_⟩
    · rw [← hp]; exact oneIdealCirclePoint_circle c R a hR ha
    · rw [← hq]; exact oneIdealCirclePoint_circle c R b hR hb

/-- Source-level reuse of the accepted actual pair-to-vertical normalization. The genuine
circle is supplied by the current accepted parameter construction, with no legacy stack. -/
theorem canonical_exists_pair_vertical (p q : ℍ) :
    ∃ S : SL(2, ℝ), (S • p).re = 0 ∧ (S • q).re = 0 := by
  by_cases hx : p.re = q.re
  · let S : SL(2, ℝ) := ⟨!![1, -p.re; 0, 1], by norm_num⟩
    refine ⟨S, ?_, ?_⟩
    · rw [specialLinear_smul_re]; simp [S]
    · rw [specialLinear_smul_re]; simp [S, hx]
  · obtain ⟨c, R, hR, hp, hq⟩ := finite_pair_real_circle p q hx
    let A := endpointFrame (c - R) (c + R) (by linarith)
    refine ⟨A⁻¹, ?_, ?_⟩
    · apply (endpointFrame_inv_re_eq_zero_iff (c - R) (c + R) (by linarith) p).mpr
      nlinarith only [hp]
    · apply (endpointFrame_inv_re_eq_zero_iff (c - R) (c + R) (by linarith) q).mpr
      nlinarith only [hq]

/-- Every genuinely noncollinear finite triple has a real SL vertical-side frame. Only the
actual heights of its first two vertices are sorted; both sides of the third vertex remain. -/
theorem canonical_finite_vertical_frame (p q r : ℍ)
    (hnd : orient (klein p) (klein q) (klein r) ≠ 0) :
    ∃ S : SL(2, ℝ), ∃ a b : ℍ, a.re = 0 ∧ b.re = 0 ∧ a.im < b.im ∧
      ((S • p = a ∧ S • q = b) ∨ (S • p = b ∧ S • q = a)) ∧ (S • r).re ≠ 0 := by
  obtain ⟨S, hp, hq⟩ := canonical_exists_pair_vertical p q
  have hpq : p ≠ q := by
    intro he
    exact hnd (by rw [he]; simp [orient])
  have hheight : (S • p).im ≠ (S • q).im := by
    intro hh
    have he := UpperHalfPlane.ext_re_im (hp.trans hq.symm) hh
    exact hpq (by simpa using congrArg (fun z : ℍ => S⁻¹ • z) he)
  have hr : (S • r).re ≠ 0 := by
    intro hre
    let g := Matrix.SpecialLinearGroup.mapGL ℝ S
    have hd : g.val.det = 1 := by simp [g]
    have hs (z : ℍ) : g • z = S • z := rfl
    have ht := idealFrame_cross_action_identity g (klein p) (klein q) (klein r)
      (kleinActionDenom_pos g _ (klein_norm_lt_one p)).ne'
      (kleinActionDenom_pos g _ (klein_norm_lt_one q)).ne'
      (kleinActionDenom_pos g _ (klein_norm_lt_one r)).ne'
    have hz : orient (klein (S • p)) (klein (S • q)) (klein (S • r)) = 0 := by
      simp [orient, cross, klein, hp, hq, hre]
    change _ * _ * _ * orient (kleinAction g (klein p)) (kleinAction g (klein q))
      (kleinAction g (klein r)) = 8 * g.val.det ^ 3 * orient (klein p) (klein q) (klein r) at ht
    simp only [kleinAction_klein, hs, hd, one_pow, hz, mul_zero] at ht
    exact hnd (by linarith)
  rcases hheight.lt_or_gt with hlt | hlt
  · exact ⟨S, S • p, S • q, hp, hq, hlt, Or.inl ⟨rfl, rfl⟩, hr⟩
  · exact ⟨S, S • q, S • p, hq, hp, hlt, Or.inr ⟨rfl, rfl⟩, hr⟩

end WP.Geometry.HyperbolicGaussBonnet
