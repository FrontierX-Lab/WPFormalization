import Papers.WP.Proof.Geometry.ActualFermiCollarPullback.FermiAreaChange
import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.Mobius

/-! Putting an actual regular level into Fermi coordinates with the waist
tangent at the chosen point. This lets the local perimeter comparison
approach the true length coefficient. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open scoped UpperHalfPlane MatrixGroups ComplexConjugate
open WP.V5.Stage1.FermiCollar WP.V5.Spectral.FilledWeightCocycle

private theorem exists_fermi_frame_with_derivative (z : ℍ) {v : ℂ} (hv : ‖v‖ = 1) :
    ∃ A : SL(2, ℝ), A • UpperHalfPlane.I = z ∧
      HasDerivAt (mobiusComplex A) ((z.im : ℂ) * v) Complex.I := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq v (n := 2) (by norm_num)
  have hn : ‖w‖ ^ 2 = 1 := by
    rw [← norm_pow, hw, hv]
  have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, ← sq] using (Complex.normSq_eq_norm_sq w).trans hn
  have hprod : conj w * w = 1 := by
    apply Complex.ext
    · simp [Complex.mul_re, ← sq, hsq]
    · simp [Complex.mul_im]
      ring
  have hcw : conj w ≠ 0 := by
    intro h
    simp [h] at hprod
  let R : SL(2, ℝ) := ⟨!![w.re, w.im; -w.im, w.re], by
    rw [Matrix.det_fin_two_of]
    nlinarith [hsq]⟩
  let s := Real.sqrt z.im
  have hs : 0 < s := Real.sqrt_pos.2 z.im_pos
  have hss : s ^ 2 = z.im := Real.sq_sqrt z.im_pos.le
  let T : SL(2, ℝ) := ⟨!![s, z.re / s; 0, s⁻¹], by
    rw [Matrix.det_fin_two_of]
    simpa using mul_inv_cancel₀ hs.ne'⟩
  have hR : R • UpperHalfPlane.I = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    change ((w.re : ℂ) * Complex.I + w.im) / ((-w.im : ℝ) * Complex.I + w.re) = Complex.I
    have hden : ((-w.im : ℝ) : ℂ) * Complex.I + w.re = conj w := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    rw [hden, div_eq_iff hcw]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hT : T • UpperHalfPlane.I = z := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    change ((s : ℂ) * Complex.I + ((z.re / s : ℝ) : ℂ)) /
      (((0 : ℝ) : ℂ) * Complex.I + ((s⁻¹ : ℝ) : ℂ)) = (z : ℂ)
    simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_inv]
    rw [div_inv_eq_mul, Complex.ofReal_div]
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hss' : (s : ℂ) ^ 2 = (z.im : ℂ) := by exact_mod_cast hss
    calc
      _ = (z.re : ℂ) + (s : ℂ) ^ 2 * Complex.I := by field_simp; ring
      _ = z := by rw [hss']; exact Complex.re_add_im _
  have hdenR : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ R) UpperHalfPlane.I =
      conj w := by
    change ((-w.im : ℝ) : ℂ) * Complex.I + w.re = _
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hdenT : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ T) UpperHalfPlane.I =
      (s : ℂ)⁻¹ := by
    change ((0 : ℝ) : ℂ) * Complex.I + ((s⁻¹ : ℝ) : ℂ) = _
    simp
  have hDR : HasDerivAt (mobiusComplex R) v Complex.I := by
    have h := (UpperHalfPlane.hasStrictDerivAt_smul
      (g := Matrix.SpecialLinearGroup.mapGL ℝ R) (by simp) UpperHalfPlane.I).hasDerivAt
    have hv' : 1 / (conj w) ^ 2 = v := by
      rw [← hw, one_div, ← inv_pow]
      congr 1
      apply mul_left_cancel₀ hcw
      rw [mul_inv_cancel₀ hcw, hprod]
    have hdet : (Matrix.SpecialLinearGroup.mapGL ℝ R).val.det = 1 := by simp
    rw [hdet, Complex.ofReal_one, hdenR, hv'] at h
    exact h
  have hDT : HasDerivAt (mobiusComplex T) (z.im : ℂ) Complex.I := by
    have h := (UpperHalfPlane.hasStrictDerivAt_smul
      (g := Matrix.SpecialLinearGroup.mapGL ℝ T) (by simp) UpperHalfPlane.I).hasDerivAt
    have hss' : (s : ℂ) ^ 2 = (z.im : ℂ) := by exact_mod_cast hss
    have hdet : (Matrix.SpecialLinearGroup.mapGL ℝ T).val.det = 1 := by simp
    rw [hdet, Complex.ofReal_one, hdenT, one_div, ← inv_pow, inv_inv, hss'] at h
    exact h
  have hm : mobiusComplex R Complex.I = Complex.I := by
    change ((R • UpperHalfPlane.ofComplex (UpperHalfPlane.I : ℂ) : ℍ) : ℂ) = _
    rw [UpperHalfPlane.ofComplex_apply, hR]
    rfl
  have hcomp : mobiusComplex (T * R) = mobiusComplex T ∘ mobiusComplex R := by
    funext t
    change _ = ((T • UpperHalfPlane.ofComplex (R • UpperHalfPlane.ofComplex t : ℍ) : ℍ) : ℂ)
    rw [UpperHalfPlane.ofComplex_apply]
    exact congrArg (fun p : ℍ => (p : ℂ)) (mul_smul _ _ _)
  exact ⟨T * R, by rwa [mul_smul, hR], hcomp.symm ▸ ((hm.symm ▸ hDT).comp _ hDR)⟩

/-- The physical Fermi map can be centered at any actual regular point of
a smooth lifted level. Its positive radial vector pairs positively with the
derivative, and its angular vector is in the tangent line of the level. -/
theorem exists_tangent_aligned_fermi_frame (z : ℍ) {f : ℂ → ℝ}
    (hf : ContDiffAt ℝ 1 f (z : ℂ)) (hregular : fderiv ℝ f (z : ℂ) ≠ 0) :
    ∃ A : SL(2, ℝ), A • UpperHalfPlane.I = z ∧
      let u : ℝ × ℝ → ℝ := fun p => f (A • fermiPoint p.1 p.2 : ℍ)
      ContDiffAt ℝ 1 u (0, 0) ∧
        0 < fderiv ℝ u (0, 0) (1, 0) ∧ fderiv ℝ u (0, 0) (0, 1) = 0 := by
  let L := fderiv ℝ f (z : ℂ)
  let v : ℂ := ⟨L 1, L Complex.I⟩
  have hL (w : ℂ) : L w = w.re * L 1 + w.im * L Complex.I := by
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      simp [Complex.real_smul, Complex.re_add_im]
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hv : v ≠ 0 := by
    intro h
    apply hregular
    ext w
    have h₁ : L 1 = 0 := congrArg Complex.re h
    have h₂ : L Complex.I = 0 := congrArg Complex.im h
    change L w = 0
    rw [hL w, h₁, h₂, mul_zero, mul_zero, add_zero]
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let c : ℂ := (‖v‖⁻¹ : ℝ) • v
  have hc : ‖c‖ = 1 := by
    simp [c, hnorm.ne']
  obtain ⟨A, hA, hDeriv⟩ := exists_fermi_frame_with_derivative z hc
  let B : ℝ × ℝ → ℂ := fun p => (fermiPoint p.1 p.2 : ℍ)
  let E := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have hB0 : B (0, 0) = Complex.I := by
    apply Complex.ext <;> simp [B, fermiPoint]
  have hBi : B (0, 0) = (UpperHalfPlane.I : ℂ) := hB0
  have hF : fermiPlaneFDeriv 1 (0, 0) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    ext <;> simp [fermiPlaneFDeriv, Matrix.toLin_finTwoProd_toContinuousLinearMap,
      fermiRadialVector, fermiAngularVector, fermiVelocity]
  have hEB : E ∘ fermiPlane 1 = B := by
    funext p
    apply Complex.ext <;> simp [E, B, fermiPlane]
  have hB : HasFDerivAt B E (0, 0) := by
    simpa only [hEB, hF, ContinuousLinearMap.comp_id] using
      E.hasFDerivAt.comp (0, 0) (hasFDerivAt_fermiPlane 1 (0, 0))
  have hE1 : E (1, 0) = 1 := by apply Complex.ext <;> simp [E]
  have hE2 : E (0, 1) = Complex.I := by apply Complex.ext <;> simp [E]
  have hDiff := hDeriv.hasFDerivAt.restrictScalars ℝ
  rw [← hB0] at hDiff
  have hBase : mobiusComplex A (B (0, 0)) = (z : ℂ) := by
    rw [hBi, mobiusComplex, UpperHalfPlane.ofComplex_apply, hA]
  have hU := hf.differentiableAt_one.hasFDerivAt
  rw [← hBase] at hU
  have hChain := hU.comp (0, 0) (hDiff.comp (0, 0) hB)
  have hEq : (fun p => f (A • fermiPoint p.1 p.2 : ℍ)) = f ∘ mobiusComplex A ∘ B := by
    funext p
    simp [B, mobiusComplex, Function.comp_def, UpperHalfPlane.ofComplex_apply]
  have hAcont : ContDiffAt ℝ 1 (mobiusComplex A) (B (0, 0)) := by
    rw [hB0]
    have h := UpperHalfPlane.analyticAt_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ A)
      (by simp) UpperHalfPlane.I
    exact h.contDiffAt.restrict_scalars ℝ
  have hBcont : ContDiffAt ℝ 1 B (0, 0) := by
    have hexp : ContDiff ℝ 1 (fun p : ℝ × ℝ => Real.exp p.2) :=
      Real.contDiff_exp.comp contDiff_snd
    have hsinh : ContDiff ℝ 1 (fun p : ℝ × ℝ => Real.sinh p.1) :=
      Real.contDiff_sinh.comp contDiff_fst
    have hcosh : ContDiff ℝ 1 (fun p : ℝ × ℝ => Real.cosh p.1) :=
      Real.contDiff_cosh.comp contDiff_fst
    have hne (p : ℝ × ℝ) : Real.cosh p.1 ≠ 0 := (Real.cosh_pos _).ne'
    have hplane : ContDiff ℝ 1 (fermiPlane 1) := by
      change ContDiff ℝ 1 (fun p : ℝ × ℝ =>
        (Real.exp (1 * p.2) * Real.sinh p.1 / Real.cosh p.1,
          Real.exp (1 * p.2) / Real.cosh p.1))
      simpa only [one_mul, Pi.div_apply] using
        (((hexp.mul hsinh).div hcosh hne).prodMk (hexp.div hcosh hne))
    rw [← hEB]
    exact E.contDiff.contDiffAt.comp (0, 0) hplane.contDiffAt
  have hEval (p : ℝ × ℝ) :
      fderiv ℝ (f ∘ mobiusComplex A ∘ B) (0, 0) p = L (((z.im : ℂ) * c) * E p) := by
    rw [hChain.fderiv, hBase]
    change L (E p * ((z.im : ℂ) * c)) = _
    rw [mul_comm (E p)]
  refine ⟨A, hA, ?_⟩
  dsimp only
  rw [hEq]
  refine ⟨(hBase ▸ hf).comp (0, 0) (hAcont.comp (0, 0) hBcont), ?_, ?_⟩
  · rw [hEval, hE1, mul_one]
    change 0 < L (z.im • ((‖v‖⁻¹ : ℝ) • v))
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hL]
    change 0 < z.im * (‖v‖⁻¹ * (L 1 * L 1 + L Complex.I * L Complex.I))
    have hpos : 0 < L 1 * L 1 + L Complex.I * L Complex.I := by
      have hh := Complex.normSq_pos.mpr hv
      simpa [Complex.normSq_apply, v] using hh
    positivity
  · rw [hEval, hE2]
    have he : ((z.im : ℂ) * c) * Complex.I =
        z.im • ((‖v‖⁻¹ : ℝ) • (v * Complex.I)) := by
      simp [c, Complex.real_smul, mul_assoc]
    have hzero : L (v * Complex.I) = 0 := by
      rw [hL (v * Complex.I)]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
        mul_one, zero_sub, add_zero, v]
      ring
    rw [he, map_smul, map_smul, hzero, smul_zero, smul_zero]

end WP.Spectral.RelativeGeodesic
