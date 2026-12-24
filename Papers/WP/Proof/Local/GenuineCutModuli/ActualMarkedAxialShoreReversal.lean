import Papers.WP.Proof.Local.GenuineCutModuli.ActualMarkedAxialWallShore

/-! Opposite primitive directions and either genuine ideal endpoint give
one common side relation for the actual disjoint lifted walls. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicBoundary

open WP.Geometry.HyperbolicModel.Axial Classification WP.Geometry.HyperbolicCollar
open WP.V5.Local.FN

private theorem quarterTurn_diag (r : ℝ) : quarterTurn*diagonal r = diagonal (-r)*quarterTurn := by
  apply Subtype.ext
  change quarterTurn.val*(diagonal r).val = (diagonal (-r)).val*quarterTurn.val
  rw [diagonal_val,diagonal_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quarterTurn,Matrix.mul_apply,Fin.sum_univ_two,neg_div,Real.exp_neg]

private theorem firstColumn_quarterTurn (P : SL(2,ℝ)) :
    (P*quarterTurn) 0 0*(P*quarterTurn) 1 0 = P 0 1*P 1 1 := by
  change (P.val*quarterTurn.val) 0 0*(P.val*quarterTurn.val) 1 0 = _
  simp [Matrix.mul_apply,Fin.sum_univ_two,quarterTurn]

private theorem inverse_marked_axial_step (F : ℍ ≃ₜ ℍ) (P Q : SL(2,ℝ)) (L' B' : ℝ)
    (hStep : ∀ z : ℍ, F (P • (diagonal L' • z)) = Q • (diagonal B' • (Q⁻¹ • F (P • z))))
    (z : ℍ) : F (P • (diagonal (-L') • z)) = Q • (diagonal (-B') • (Q⁻¹ • F (P • z))) := by
  calc
    F (P • (diagonal (-L') • z)) =
        Q • (diagonal (-B') • (Q⁻¹ • F (P • (diagonal L' • (diagonal (-L') • z))))) := by
      rw [hStep,inv_smul_smul,← diagonal_inv B',inv_smul_smul,smul_inv_smul]
    _ = _ := by rw [← diagonal_inv L',smul_inv_smul]

private theorem marked_original_paired_axial_wall_shore_with_first
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F) (L B L' B' : ℝ)
    (hL : 0 < L) (hB : B ≠ 0) (hL' : 0 < L') (hB' : B' ≠ 0)
    (hP : ∀ z : ℍ, F (diagonal L • z) = diagonal B • F z)
    (P Q : SL(2,ℝ))
    (hStep : ∀ z : ℍ, F (P • (diagonal L' • z)) =
      Q • (diagonal B' • (Q⁻¹ • F (P • z))))
    (hOffP : ∀ t : ℝ, (P • axis t).re ≠ 0) (hOffQ : ∀ t : ℝ, (Q • axis t).re ≠ 0)
    (hP₀ : P 0 0*P 1 0 ≠ 0) (p q : ℝ) :
    0 < B*(P • axis p).re*(Q • axis q).re := by
  rcases lt_or_gt_of_ne hB' with hn | hp
  · have hQ' (t : ℝ) : ((Q*quarterTurn) • axis t).re ≠ 0 := by
      rw [mul_smul,quarterTurn_axis]
      exact hOffQ (-t)
    have hStep' (z : ℍ) : F (P • (diagonal L' • z)) = (Q*quarterTurn) •
        (diagonal (-B') • ((Q*quarterTurn)⁻¹ • F (P • z))) := by
      rw [hStep,mul_inv_rev]
      simp only [mul_smul]
      rw [← mul_smul quarterTurn (diagonal (-B')),quarterTurn_diag,neg_neg,mul_smul,smul_inv_smul]
    have h := marked_original_paired_axial_wall_shore F hF L B L' (-B') hL hB hL'
      (neg_pos.mpr hn) hP P (Q*quarterTurn) hStep' hOffP hQ' hP₀ p (-q)
    rwa [mul_smul,quarterTurn_axis,neg_neg] at h
  · exact marked_original_paired_axial_wall_shore F hF L B L' B' hL hB hL' hp hP P Q
      hStep hOffP hOffQ hP₀ p q

/-- The exact physical side relation holds for arbitrary nonzero signed
primitive periods of the target marking and either original ideal end. -/
theorem marked_original_axial_walls_shore
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F) (L B L' B' : ℝ)
    (hL : 0 < L) (hB : B ≠ 0) (hL' : 0 < L') (hB' : B' ≠ 0)
    (hP : ∀ z : ℍ, F (diagonal L • z) = diagonal B • F z)
    (P Q : SL(2,ℝ))
    (hStep : ∀ z : ℍ, F (P • (diagonal L' • z)) =
      Q • (diagonal B' • (Q⁻¹ • F (P • z))))
    (hOffP : ∀ t : ℝ, (P • axis t).re ≠ 0) (hOffQ : ∀ t : ℝ, (Q • axis t).re ≠ 0)
    (p q : ℝ) : 0 < B*(P • axis p).re*(Q • axis q).re := by
  by_cases hZ : P 0 0*P 1 0 = 0
  · have hLast : P 0 1*P 1 1 ≠ 0 := by
      intro hZ'
      have hz := mobiusDilationSlope_eq P (axis 0) 0
      rw [hZ,hZ'] at hz
      simp only [axis_re,zero_mul,zero_div,mul_zero,add_zero] at hz
      unfold mobiusDilationSlope at hz
      rw [← diagonal_smul] at hz
      have hEq : diagonal 0 • axis 0 = axis 0 := by rw [diagonal_axis,add_zero]
      rw [hEq] at hz
      exact hOffP 0 ((div_eq_zero_iff.mp hz).resolve_right (P • axis 0).im_ne_zero)
    have hP' (t : ℝ) : ((P*quarterTurn) • axis t).re ≠ 0 := by
      rw [mul_smul,quarterTurn_axis]
      exact hOffP (-t)
    have hStep' (z : ℍ) : F ((P*quarterTurn) • (diagonal L' • z)) =
        Q • (diagonal (-B') • (Q⁻¹ • F ((P*quarterTurn) • z))) := by
      rw [mul_smul,← mul_smul quarterTurn,quarterTurn_diag,mul_smul,mul_smul]
      exact inverse_marked_axial_step F P Q L' B' hStep (quarterTurn • z)
    have h := marked_original_paired_axial_wall_shore_with_first F hF L B L' (-B') hL hB hL'
      (neg_ne_zero.mpr hB') hP (P*quarterTurn) Q hStep' hP' hOffQ
      (by rwa [firstColumn_quarterTurn]) (-p) q
    rwa [mul_smul,quarterTurn_axis,neg_neg] at h
  · exact marked_original_paired_axial_wall_shore_with_first F hF L B L' B' hL hB hL' hB' hP
      P Q hStep hOffP hOffQ hZ p q

end WP.Geometry.HyperbolicBoundary
