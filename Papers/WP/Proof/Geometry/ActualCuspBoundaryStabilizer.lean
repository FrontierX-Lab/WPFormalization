import Papers.WP.Proof.Geometry.ActualIdealCuspEndpoints

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Matrix
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicGaussBonnet

/-- The original SL boundary action fixes infinity precisely when its genuine matrix
is upper triangular. This is only a coordinate criterion, not a parabolic assertion. -/
theorem kleinAction_I_iff_lower_zero (A : SL(2, ℝ)) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) Complex.I = Complex.I ↔ A 1 0 = 0 := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  have hD : kleinActionDenom g Complex.I ≠ 0 :=
    (kleinActionDenom_pos_closed g Complex.I (by norm_num)).ne'
  constructor
  · intro he
    have hh : (kleinActionDenom g Complex.I)⁻¹ * (kleinActionNumer g Complex.I).im = 1 := by
      simpa only [kleinAction, fractionalAffine, Complex.smul_im, smul_eq_mul, Complex.I_im]
        using congrArg Complex.im he
    have hi : (kleinActionNumer g Complex.I).im = kleinActionDenom g Complex.I := by
      field_simp at hh
      exact hh
    norm_num [kleinActionNumer, kleinActionDenom, g] at hi
    nlinarith [sq_nonneg (A 1 0)]
  · intro hc
    have hN : kleinActionNumer g Complex.I = kleinActionDenom g Complex.I • Complex.I := by
      apply Complex.ext <;>
        norm_num [kleinActionNumer, kleinActionDenom, g, hc, Complex.smul_re, Complex.smul_im]
      all_goals norm_num [← Complex.ofReal_pow]
    change (kleinActionDenom g Complex.I)⁻¹ • kleinActionNumer g Complex.I = Complex.I
    rw [hN, smul_smul, inv_mul_cancel₀ hD, one_smul]

/-- The stabilizer subgroup is the actual original rational boundary action. -/
def kleinBoundaryStabilizer (Γ : Subgroup SL(2, ℝ)) (w : ℂ) (hw : ‖w‖ ≤ 1) : Subgroup Γ where
  carrier := {a | kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (a : SL(2, ℝ))) w = w}
  one_mem' := by
    change kleinAction (1 : GL (Fin 2) ℝ) w = w
    exact kleinAction_one_closed (by simpa using hw)
  mul_mem' := by
    intro a b ha hb
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((a : SL(2, ℝ)) * (b : SL(2, ℝ)))) w = w
    rw [slKleinAction_mul_closed _ _ (by simpa using hw), hb, ha]
  inv_mem' := by
    intro a ha
    have hh := congrArg (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (a : SL(2, ℝ)))⁻¹) ha
    rw [kleinAction_inv_closedDisk _ (by simpa using hw)] at hh
    exact hh.symm

/-- A real upper triangular SL map sends some actual point of every positive-height
horoball back into that same horoball. No discrete-group classification is repeated. -/
theorem exists_high_point_upper (A : SL(2, ℝ)) (hc : A 1 0 = 0) (Y : ℝ) (hY : 0 < Y) :
    ∃ z : ℍ, Y < z.im ∧ Y < (A • z).im := by
  have hdet : A 0 0 * A 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hc, mul_zero, sub_zero] using A.det_coe
  have hd : A 1 1 ≠ 0 := by intro he; rw [he, mul_zero] at hdet; norm_num at hdet
  let H := max Y (Y * (A 1 1)^2) + 1
  have hH : 0 < H := by dsimp only [H]; linarith [le_max_left Y (Y * (A 1 1)^2)]
  let z : ℍ := ⟨⟨0, H⟩, hH⟩
  have him : (A • z).im = z.im / (A 1 1)^2 := by
    change ((Matrix.SpecialLinearGroup.mapGL ℝ A) • z).im = _
    rw [UpperHalfPlane.im_smul_eq_div_normSq]
    norm_num [UpperHalfPlane.denom, hc, Complex.normSq_apply, pow_two]
  refine ⟨z, ?_, ?_⟩
  · change Y < H
    dsimp only [H]
    linarith [le_max_left Y (Y * (A 1 1)^2)]
  · rw [him]
    apply (lt_div_iff₀ (sq_pos_of_ne_zero hd)).mpr
    change Y * (A 1 1)^2 < H
    dsimp only [H]
    linarith [le_max_right Y (Y * (A 1 1)^2)]

end WP.Geometry.HyperbolicGaussBonnet

namespace WP.Geometry.HyperbolicCusps

/-- Fixing the actual cusp pole forces a genuine self-identification of its existing
small-displacement horoball, so the accepted precise-invariance theorem gives a power.
The known primitive cusp is essential; arbitrary boundary stabilizers are not classified. -/
theorem cusp_boundary_fix_is_power (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (a : Γ) (hfix : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (a : SL(2, ℝ)))
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) :
    ∃ n : ℤ, a = γ ^ n := by
  have hI : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  have hP := kleinAction_maps_closedDisk (Matrix.SpecialLinearGroup.mapGL ℝ P) hI
  have hframe : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (inFrame P a)) Complex.I =
      Complex.I := by
    unfold inFrame
    rw [slKleinAction_mul_closed _ _ hI, slKleinAction_mul_closed _ _ hP, hfix, map_inv,
      kleinAction_inv_closedDisk _ hI]
  have hc := (kleinAction_I_iff_lower_zero (inFrame P a)).mp hframe
  let Y := |q| / (2 * Real.sinh (1 / 8))
  have hY : 0 < Y := div_pos (abs_pos.mpr hq)
    (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by norm_num)))
  obtain ⟨z, hz, haz⟩ := exists_high_point_upper (inFrame P a) hc Y hY
  have hzH : P • z ∈ displacementRegion γ (1 / 8) := by
    rw [displacementRegion_horoball P γ q (1 / 8) (by norm_num) hform]
    exact ⟨z, hz, rfl⟩
  have haH : (a : SL(2, ℝ)) • (P • z) ∈ displacementRegion γ (1 / 8) := by
    rw [displacementRegion_horoball P γ q (1 / 8) (by norm_num) hform]
    refine ⟨inFrame P a • z, haz, ?_⟩
    unfold inFrame
    simp only [mul_smul, smul_inv_smul]
  exact parabolic_identification_is_power Γ γ hγ.1 hγ.2.1 hγ.2.2 (1 / 8) (by norm_num)
    a (P • z) hzH haH

/-- The complete actual boundary stabilizer of this actual primitive cusp is its powers,
including both trace representatives and either sign of the genuine period. -/
theorem cusp_boundary_stabilizer_iff (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) (a : Γ) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (a : SL(2, ℝ)))
        (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I ↔ ∃ n : ℤ, a = γ ^ n := by
  constructor
  · exact cusp_boundary_fix_is_power Γ γ hγ P q hq hform a
  · rintro ⟨n, rfl⟩
    have hI : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
    have hw : ‖kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I‖ ≤ 1 := by
      simpa using kleinAction_maps_closedDisk (Matrix.SpecialLinearGroup.mapGL ℝ P) hI
    let S := kleinBoundaryStabilizer Γ
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I) hw
    have hγS : γ ∈ S := by
      have hc : (inFrame P γ) 1 0 = 0 := by
        rcases hform with h | h
        · rw [h]
          norm_num [unipotent]
        · rw [h]
          change -(0 : ℝ) = 0
          norm_num
      have hfix := (kleinAction_I_iff_lower_zero (inFrame P γ)).mpr hc
      have hh := congrArg (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P)) hfix
      rw [← slKleinAction_mul_closed _ _ hI] at hh
      have he : P * inFrame P (γ : SL(2, ℝ)) = (γ : SL(2, ℝ)) * P := by
        unfold inFrame
        group
      rw [he, slKleinAction_mul_closed _ _ hI] at hh
      exact hh
    exact S.zpow_mem hγS n

end WP.Geometry.HyperbolicCusps
