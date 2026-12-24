import Papers.WP.Proof.Spectral.Hecke.Poincare.ActualConePoincare
import Papers.WP.Proof.Spectral.Hecke.Poincare.SeparatedOrbitSeries

/-! The original width-two orbit is uniformly separated by integrality of
the actual matrices. Area packing gives its endpoint upper bound. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.HeckePoincareProof
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelWordProof WP.Geometry.HyperbolicMargulis

private def IntegralEntries (A : SL(2,ℝ)) := ∀ i j : Fin 2, ∃ k : ℤ, (k : ℝ) = A i j

private theorem IntegralEntries.one : IntegralEntries (1 : SL(2,ℝ)) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨1,by norm_num⟩
  · exact ⟨0,by norm_num⟩
  · exact ⟨0,by norm_num⟩
  · exact ⟨1,by norm_num⟩

private theorem IntegralEntries.mul {A B : SL(2,ℝ)} (hA : IntegralEntries A) (hB : IntegralEntries B) :
    IntegralEntries (A*B) := by
  intro i j
  obtain ⟨a,ha⟩ := hA i 0
  obtain ⟨b,hb⟩ := hA i 1
  obtain ⟨c,hc⟩ := hB 0 j
  obtain ⟨d,hd⟩ := hB 1 j
  refine ⟨a*c+b*d,?_⟩
  push_cast
  rw [ha,hb,hc,hd]
  change _ = (A.val*B.val) i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]

private theorem IntegralEntries.inv {A : SL(2,ℝ)} (hA : IntegralEntries A) :
    IntegralEntries A⁻¹ := by
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact hA 1 1
  · obtain ⟨k,hk⟩ := hA 0 1
    exact ⟨-k,by simpa using congrArg Neg.neg hk⟩
  · obtain ⟨k,hk⟩ := hA 1 0
    exact ⟨-k,by simpa using congrArg Neg.neg hk⟩
  · exact hA 0 0

private theorem actualDigit_integral (d : HeckeDigit) : IntegralEntries (actualDigit 2 d) := by
  rw [actualDigit,parabolicA_zpow]
  apply IntegralEntries.mul
  · intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨1,by norm_num [parabolicA]⟩
    · exact ⟨d.value*2,by norm_num [parabolicA]⟩
    · exact ⟨0,by norm_num [parabolicA]⟩
    · exact ⟨1,by norm_num [parabolicA]⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨0,by norm_num [heckeInversion]⟩
    · exact ⟨-1,by norm_num [heckeInversion]⟩
    · exact ⟨1,by norm_num [heckeInversion]⟩
    · exact ⟨0,by norm_num [heckeInversion]⟩

private theorem actualDigitWord_integral (ds : List HeckeDigit) : IntegralEntries (actualDigitWord 2 ds) := by
  induction ds with
  | nil => exact IntegralEntries.one
  | cons d ds ih => exact (actualDigit_integral d).mul ih

private theorem integral_displacement_ge_half {A : SL(2,ℝ)} (hA : IntegralEntries A)
    (hne : A • UpperHalfPlane.I ≠ UpperHalfPlane.I) :
    1/2 ≤ dist UpperHalfPlane.I (A • UpperHalfPlane.I) := by
  let d := dist UpperHalfPlane.I (A • UpperHalfPlane.I)
  obtain ⟨a,ha⟩ := hA 0 0
  obtain ⟨b,hb⟩ := hA 0 1
  obtain ⟨c,hc⟩ := hA 1 0
  obtain ⟨e,he⟩ := hA 1 1
  let N := a^2+b^2+c^2+e^2
  have hN : (N:ℝ) = coneSquareNorm A.val := by
    simp only [N,Int.cast_add,Int.cast_pow,ha,hb,hc,he,coneSquareNorm]
  have hcosh : Real.cosh d = (N:ℝ)/2 := by rw [hN]; exact cosh_matrix_squareNorm A
  have hd : 0 < d := dist_pos.mpr hne.symm
  have h₂r : (2 : ℝ) < N := by
    have h := Real.one_lt_cosh.mpr hd.ne'
    linarith
  have h₂ : (2 : ℤ) < N := by exact_mod_cast h₂r
  have h₃ : (3 : ℝ) ≤ N := by exact_mod_cast (show (3 : ℤ) ≤ N by omega)
  have hHalf : Real.cosh (1/2 : ℝ) ≤ Real.cosh d := by linarith [cosh_half_lt]
  have hD := Real.cosh_le_cosh.mp hHalf
  rw [abs_of_nonneg hd.le,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at hD
  exact hD

theorem width_two_poincare_converges {s : ℝ} (hs : 1 < s) : PoincareConverges 2 s := by
  rw [hecke_digit_summable_iff (le_refl (2:ℝ))]
  let z (ds : List HeckeDigit) := actualDigitWord 2 ds • UpperHalfPlane.I
  have hSep (ds es : List HeckeDigit) (hne : ds ≠ es) : 1/4+1/4 ≤ dist (z ds) (z es) := by
    let A := (actualDigitWord 2 ds)⁻¹
    let B := actualDigitWord 2 es
    have hA : IntegralEntries A := (actualDigitWord_integral ds).inv
    have hB : IntegralEntries B := actualDigitWord_integral es
    have hz : A • z ds = UpperHalfPlane.I := inv_smul_smul _ _
    have hOther : A • z es = (A*B) • UpperHalfPlane.I := (mul_smul _ _ _).symm
    have hne' : (A*B) • UpperHalfPlane.I ≠ UpperHalfPlane.I := by
      intro h
      apply hne
      apply actualDigitWord_orbit_injective (le_refl (2:ℝ))
      exact (MulAction.injective A) (hz.trans (hOther.trans h).symm)
    have hGap := integral_displacement_ge_half (hA.mul hB) hne'
    have he : dist (z ds) (z es) = dist UpperHalfPlane.I ((A*B) • UpperHalfPlane.I) :=
      ((isometry_smul ℍ A).dist_eq _ _).symm.trans (congrArg₂ dist hz hOther)
    rw [he]
    linarith
  exact separated_orbit_exp_summable z (by norm_num) hSep UpperHalfPlane.I hs

#print axioms width_two_poincare_converges

end WP.V5.Spectral.HeckePoincareProof
