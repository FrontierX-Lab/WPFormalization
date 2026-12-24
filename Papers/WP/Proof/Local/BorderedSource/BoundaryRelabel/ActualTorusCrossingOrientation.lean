import Papers.WP.Proof.Local.WeilPetersson.GeodesicCut
import Papers.WP.Proof.Geometry.SemiIdealGeodesics

/-! Exact signed original half-plane motion at the common point of two
intersecting normalized hyperbolic axes. -/

noncomputable section

open scoped UpperHalfPlane MatrixGroups Matrix

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicGaussBonnet

private def verticalAxisDenominator (M : SL(2, ℝ)) (t : ℝ) : ℝ :=
  M 1 1 ^ 2 + (M 1 0 * Real.exp t) ^ 2

private theorem verticalAxisDenominator_pos (M : SL(2, ℝ)) (t : ℝ) :
    0 < verticalAxisDenominator M t := by
  by_cases h : M 1 0 = 0
  · have hd := M.property
    rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at hd
    have hn : M 1 1 ≠ 0 := by
      intro hc
      rw [hc, mul_zero] at hd
      norm_num at hd
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (mul_ne_zero h (Real.exp_pos t).ne'))

private theorem verticalAxis_frame_re (M : SL(2, ℝ)) (t : ℝ) :
    (M • axis t).re =
      (M 0 0 * M 1 0 * (Real.exp t) ^ 2 + M 0 1 * M 1 1) / verticalAxisDenominator M t := by
  rw [specialLinear_smul_re, axis_re, axis_im]
  simp only [verticalAxisDenominator, mul_zero, zero_add]
  congr 1
  ring

private theorem verticalAxis_frame_re_displacement (M : SL(2, ℝ)) (s t : ℝ)
    (hs : (M • axis s).re = 0) :
    ∃ c : ℝ, 0 < c ∧ (M • axis t).re = c * (M 0 0 * M 1 0) * (t - s) := by
  have hd := verticalAxisDenominator_pos M t
  have hAt := verticalAxisDenominator_pos M s
  rw [verticalAxis_frame_re, div_eq_zero_iff, or_iff_left hAt.ne'] at hs
  by_cases ht : t = s
  · subst t
    refine ⟨1, by norm_num, ?_⟩
    rw [verticalAxis_frame_re, hs, zero_div, sub_self, mul_zero]
  have hPos : 0 < ((Real.exp t) ^ 2 - (Real.exp s) ^ 2) / (t - s) := by
    rcases lt_or_gt_of_ne ht with hn | hp
    · exact div_pos_of_neg_of_neg
        (sub_neg.mpr ((sq_lt_sq₀ (Real.exp_pos t).le (Real.exp_pos s).le).mpr
          (Real.exp_lt_exp.mpr hn))) (sub_neg.mpr hn)
    · exact div_pos
        (sub_pos.mpr ((sq_lt_sq₀ (Real.exp_pos s).le (Real.exp_pos t).le).mpr
          (Real.exp_lt_exp.mpr hp))) (sub_pos.mpr hp)
  refine ⟨(((Real.exp t) ^ 2 - (Real.exp s) ^ 2) / (t-s)) / verticalAxisDenominator M t,
    div_pos hPos hd, ?_⟩
  rw [verticalAxis_frame_re]
  have hz : M 0 1 * M 1 1 = -(M 0 0 * M 1 0 * (Real.exp s) ^ 2) := by linarith
  rw [hz]
  field_simp [sub_ne_zero.mpr ht, hd.ne']
  ring

/-- At a common original lift, traversing the two positive-period axes gives
opposite signed motions through the other axis. The positive factors are
measured in the actual two normalizing half-plane frames. -/
theorem actual_crossing_axes_opposite_signed_motion {Γ : SurfaceGroup}
    {a b : PSLAxis Γ} (D : CutSides a) (E : CutSides b) (s t : ℝ)
    (hMeet : a.axis s = b.axis t)
    (hNoncoincident : ∃ u : ℝ, (D.normalization⁻¹ • b.axis u).re ≠ 0) :
    ∃ α β : ℝ, α * β < 0 ∧
      (∀ u : ℝ, ∃ c > (0 : ℝ), (D.normalization⁻¹ • b.axis u).re = c * α * (u - t)) ∧
      ∀ u : ℝ, ∃ c > (0 : ℝ), (E.normalization⁻¹ • a.axis u).re = c * β * (u - s) := by
  let M := D.normalization⁻¹ * E.normalization
  let N := E.normalization⁻¹ * D.normalization
  have hMN : N = M⁻¹ := by dsimp [N, M]; rw [mul_inv_rev, inv_inv]
  have hM (u : ℝ) : D.normalization⁻¹ • b.axis u = M • axis u := by
    rw [E.normalizedAxis, mul_smul]
  have hN (u : ℝ) : E.normalization⁻¹ • a.axis u = N • axis u := by
    rw [D.normalizedAxis, mul_smul]
  have ht : (M • axis t).re = 0 := by
    rw [← hM, ← hMeet, D.normalizedAxis, inv_smul_smul, axis_re]
  have hs : (N • axis s).re = 0 := by
    rw [← hN, hMeet, E.normalizedAxis, inv_smul_smul, axis_re]
  let α := M 0 0 * M 1 0
  let β := N 0 0 * N 1 0
  have hα : α ≠ 0 := by
    rintro h
    obtain ⟨u, hu⟩ := hNoncoincident
    obtain ⟨c, _, hc⟩ := verticalAxis_frame_re_displacement M t u ht
    rw [hM, hc, show M 0 0 * M 1 0 = 0 from h, mul_zero, zero_mul] at hu
    exact hu rfl
  have hEquation : α * (Real.exp t) ^ 2 + M 0 1 * M 1 1 = 0 := by
    rw [verticalAxis_frame_re, div_eq_zero_iff,
      or_iff_left (verticalAxisDenominator_pos M t).ne'] at ht
    exact ht
  have hDet := M.property
  rw [Matrix.det_fin_two] at hDet
  have hA : M 0 0 * M 1 1 > 0 := by
    have hOpp : (M 0 0 * M 1 1) * (M 0 1 * M 1 0) < 0 := by
      calc
        _ = α * (M 0 1 * M 1 1) := by dsimp [α]; ring
        _ = -(α ^ 2 * (Real.exp t) ^ 2) := by
          nlinarith only [congrArg (fun q : ℝ => α * q) hEquation]
        _ < 0 := neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero hα)
          (sq_pos_of_ne_zero (Real.exp_pos t).ne'))
    by_contra h
    have hX : M 0 0 * M 1 1 ≤ 0 := le_of_not_gt h
    have hY : M 0 1 * M 1 0 ≤ 0 := by linarith only [hDet, hX]
    exact hOpp.not_ge (mul_nonneg_of_nonpos_of_nonpos hX hY)
  have invEntries : (M⁻¹).val = !![M 1 1, -M 0 1; -M 1 0, M 0 0] := by
    change Matrix.adjugate M.val = _
    rw [Matrix.adjugate_fin_two]
  have hB : β = M 1 1 * -M 1 0 := by
    change N.val 0 0 * N.val 1 0 = _
    rw [hMN, invEntries]
    rfl
  refine ⟨α, β, ?_, ?_, ?_⟩
  · rw [hB]
    have hC : M 1 0 ≠ 0 := fun h => hα (mul_eq_zero_of_right _ h)
    calc
      _ = -(M 0 0 * M 1 1 * (M 1 0) ^ 2) := by dsimp [α]; ring
      _ < 0 := neg_lt_zero.mpr (mul_pos hA (sq_pos_of_ne_zero hC))
  · intro u
    rw [hM]
    exact verticalAxis_frame_re_displacement M t u ht
  · intro u
    rw [hN]
    exact verticalAxis_frame_re_displacement N s u hs

end WP.V5.Local.BorderedSource
