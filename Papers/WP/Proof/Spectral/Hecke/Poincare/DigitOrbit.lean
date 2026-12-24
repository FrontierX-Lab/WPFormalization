import Papers.WP.Proof.Spectral.Hecke.Poincare.ConeWidthComparison
import Papers.WP.Proof.Spectral.Hecke.Group.HeckeActionIdentities

/-! Direct separation of actual Hecke digit words on the orbit of the
original basepoint. This includes width two, where no strict expansion in
the word length is asserted. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.HeckePoincareProof
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelWordProof WP.V5.Spectral.HeckeIndexTwoProof

theorem HeckeDigit.value_ne_zero (d : HeckeDigit) : d.value ≠ 0 := by
  rcases d with ⟨ε,n⟩
  cases ε <;> simp [HeckeDigit.value] <;> omega

theorem HeckeDigit.value_injective : Function.Injective HeckeDigit.value := by
  rintro ⟨ε,n⟩ ⟨δ,m⟩ h
  cases ε <;> cases δ <;> simp [HeckeDigit.value] at h ⊢ <;> omega

theorem exists_heckeDigit_value {m : ℤ} (hm : m ≠ 0) : ∃ d : HeckeDigit, d.value = m := by
  cases m with
  | ofNat n =>
    cases n with
    | zero => exact (hm rfl).elim
    | succ n => exact ⟨(true,n),by simp [HeckeDigit.value]⟩
  | negSucc n => exact ⟨(false,n),by simp [HeckeDigit.value,Int.negSucc_eq]⟩

theorem actualDigitWord_nil (w : ℝ) : actualDigitWord w [] = 1 := rfl

theorem actualDigitWord_cons (w : ℝ) (d : HeckeDigit) (ds : List HeckeDigit) :
    actualDigitWord w (d::ds) = actualDigit w d * actualDigitWord w ds := rfl

private theorem heckeInversion_coe_smul (z : ℍ) :
    ((heckeInversion • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  norm_num [heckeInversion,div_eq_mul_inv]

private theorem translation_coe_smul (a : ℝ) (z : ℍ) :
    ((parabolicA a • z : ℍ) : ℂ) = (a : ℂ) + z := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  norm_num [parabolicA,add_comm]

theorem actualDigit_coe_smul (w : ℝ) (d : HeckeDigit) (z : ℍ) :
    ((actualDigit w d • z : ℍ) : ℂ) = (((d.value : ℝ) * w : ℝ) : ℂ) + -(z : ℂ)⁻¹ := by
  rw [actualDigit,parabolicA_zpow,mul_smul,translation_coe_smul,heckeInversion_coe_smul]

theorem actualDigit_re_strip {w : ℝ} (d : HeckeDigit) {z : ℍ} (hz : 1 ≤ ‖(z : ℂ)‖) :
    |(actualDigit w d • z).re - (d.value : ℝ)*w| < 1 := by
  let u : ℍ := heckeInversion • z
  have hn : ‖(u : ℂ)‖ ≤ 1 := by
    rw [show ((u : ℍ) : ℂ) = -(z : ℂ)⁻¹ from heckeInversion_coe_smul z,norm_neg,norm_inv]
    exact inv_le_one_of_one_le₀ hz
  have hre : |u.re| < 1 :=
    (Complex.abs_re_lt_norm.mpr u.im_pos.ne').trans_le hn
  have h : ((actualDigit w d • z : ℍ) : ℂ) = (((d.value : ℝ) * w : ℝ) : ℂ) + (u : ℂ) := by
    rw [actualDigit_coe_smul,heckeInversion_coe_smul]
  have h' : (actualDigit w d • z).re = (d.value : ℝ)*w + u.re := by
    change (↑(actualDigit w d • z : ℍ) : ℂ).re = _ + (↑u : ℂ).re
    simpa only [Complex.add_re,Complex.ofReal_re] using congrArg Complex.re h
  simpa only [h',add_sub_cancel_left] using hre

private theorem int_abs_ge_one {n : ℤ} (hn : n ≠ 0) : 1 ≤ |(n : ℝ)| := by
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · rw [abs_of_neg (by exact_mod_cast hneg)]
    exact_mod_cast (show (1 : ℤ) ≤ -n by omega)
  · rw [abs_of_pos (by exact_mod_cast hpos)]
    exact_mod_cast (show (1 : ℤ) ≤ n by omega)

theorem actualDigit_re_outside {w : ℝ} (hw : 2 ≤ w) (d : HeckeDigit) {z : ℍ}
    (hz : 1 ≤ ‖(z : ℂ)‖) : 1 < |(actualDigit w d • z).re| := by
  let t := (actualDigit w d • z).re
  let a := (d.value : ℝ)*w
  have hb : 2 ≤ |a| := by
    dsimp only [a]
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ w)]
    nlinarith [int_abs_ge_one d.value_ne_zero]
  have hNear : |t-a| < 1 := actualDigit_re_strip d hz
  have hTri : |a| ≤ |t| + |t-a| := by
    have h := abs_sub_le a t 0
    rw [sub_zero,sub_zero,abs_sub_comm a t,add_comm] at h
    exact h
  linarith

theorem actualDigitWord_orbit_norm {w : ℝ} (hw : 2 ≤ w) (ds : List HeckeDigit) :
    1 ≤ ‖((actualDigitWord w ds • UpperHalfPlane.I : ℍ) : ℂ)‖ := by
  induction ds with
  | nil => simp [actualDigitWord_nil]
  | cons d ds ih =>
    rw [actualDigitWord_cons,mul_smul]
    exact (actualDigit_re_outside hw d ih).le.trans (Complex.abs_re_le_norm _)

private theorem equal_strip_digits {w r : ℝ} (hw : 2 ≤ w) (d e : HeckeDigit)
    (hd : |r-(d.value : ℝ)*w| < 1) (he : |r-(e.value : ℝ)*w| < 1) : d = e := by
  by_contra hne
  have hne' : d.value - e.value ≠ 0 :=
    sub_ne_zero.mpr (fun h => hne (HeckeDigit.value_injective h))
  have hFar : 2 ≤ |(d.value : ℝ)*w - (e.value : ℝ)*w| := by
    rw [← sub_mul,abs_mul,abs_of_nonneg (by linarith : 0 ≤ w),← Int.cast_sub]
    nlinarith [int_abs_ge_one hne']
  have hTri := abs_sub_le ((d.value : ℝ)*w) r ((e.value : ℝ)*w)
  rw [abs_sub_comm ((d.value : ℝ)*w) r] at hTri
  linarith

theorem actualDigitWord_orbit_injective {w : ℝ} (hw : 2 ≤ w) :
    Function.Injective (fun ds => actualDigitWord w ds • UpperHalfPlane.I) := by
  intro ds
  induction ds with
  | nil =>
    intro es h
    cases es with
    | nil => rfl
    | cons e es =>
      dsimp only at h
      rw [actualDigitWord_nil,one_smul,actualDigitWord_cons,mul_smul] at h
      have hp := actualDigit_re_outside hw e (actualDigitWord_orbit_norm hw es)
      rw [← h] at hp
      norm_num at hp
  | cons d ds ih =>
    intro es h
    cases es with
    | nil =>
      dsimp only at h
      rw [actualDigitWord_nil,one_smul,actualDigitWord_cons,mul_smul] at h
      have hp := actualDigit_re_outside hw d (actualDigitWord_orbit_norm hw ds)
      rw [h] at hp
      norm_num at hp
    | cons e es =>
      dsimp only at h
      rw [actualDigitWord_cons,actualDigitWord_cons,mul_smul,mul_smul] at h
      have hd := actualDigit_re_strip (w := w) d (actualDigitWord_orbit_norm hw ds)
      have he := actualDigit_re_strip (w := w) e (actualDigitWord_orbit_norm hw es)
      rw [h] at hd
      have hde := equal_strip_digits hw d e hd he
      subst e
      congr 1
      apply ih
      simpa only [inv_smul_smul] using congrArg (fun z : ℍ => (actualDigit w d)⁻¹ • z) h

#print axioms actualDigitWord_orbit_injective

end WP.V5.Spectral.HeckePoincareProof
