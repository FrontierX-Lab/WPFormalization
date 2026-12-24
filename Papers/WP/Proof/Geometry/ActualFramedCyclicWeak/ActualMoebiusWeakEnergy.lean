import Papers.WP.Proof.Geometry.ActualFramedCyclicWeak.ActualMoebiusWeakCoordinates

/-! Weak covectors in the actual Mobius frame have precisely the original
Poincare energy. This algebra uses no regularity of the covector field. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

private theorem complexCotangent_apply (L : ℂ →L[ℝ] ℂ) (c : ℂ) :
    L c = c.re • L 1 + c.im • L Complex.I := by
  have h : c = c.re • (1 : ℂ) + c.im • Complex.I := by apply Complex.ext <;> simp
  calc
    L c = L (c.re • (1 : ℂ) + c.im • Complex.I) := congrArg L h
    _ = _ := by rw [map_add, map_smul, map_smul]

private theorem complexCotangent_rotation (L : ℂ →L[ℝ] ℂ) (c : ℂ) :
    ‖L c‖ ^ 2 + ‖L (c * Complex.I)‖ ^ 2 =
      Complex.normSq c * (‖L 1‖ ^ 2 + ‖L Complex.I‖ ^ 2) := by
  rw [complexCotangent_apply L c, complexCotangent_apply L (c * Complex.I)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, add_zero, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im]
  ring

theorem hasFDerivAt_moebiusPlane (A : SL(2, ℝ)) (z : ℍ) :
    HasFDerivAt (moebiusPlane A)
      ((Complex.equivRealProdCLM : ℂ →L[ℝ] Plane).comp
        (((((Matrix.SpecialLinearGroup.mapGL ℝ A).val.det : ℂ) /
          UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ A) z ^ 2) •
            (1 : ℂ →L[ℝ] ℂ)).comp (Complex.equivRealProdCLM.symm : Plane →L[ℝ] ℂ)))
      (z.re, z.im) := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  have hg : 0 < g.val.det := by simp [g]
  have hm : HasFDerivAt (moebiusComplex g)
      ((g.val.det / UpperHalfPlane.denom g z ^ 2) • (1 : ℂ →L[ℝ] ℂ)) (z : ℂ) :=
    (UpperHalfPlane.hasStrictDerivAt_smul hg z).hasDerivAt.complexToReal_fderiv
  have hz : Complex.equivRealProdCLM.symm (z.re, z.im) = (z : ℂ) := by
    apply Complex.ext <;> rfl
  have hm' : HasFDerivAt (moebiusComplex g)
      ((g.val.det / UpperHalfPlane.denom g z ^ 2) • (1 : ℂ →L[ℝ] ℂ))
        (Complex.equivRealProdCLM.symm (z.re, z.im)) := by
    rw [hz]
    exact hm
  exact Complex.equivRealProdCLM.hasFDerivAt.comp (z.re, z.im)
    (hm'.comp (z.re, z.im) Complex.equivRealProdCLM.symm.hasFDerivAt)

theorem actual_moebius_cotangent_energy (A : SL(2, ℝ)) (L : Plane →L[ℝ] ℂ) (z : ℍ) :
    z.im ^ 2 *
      (‖L (fderiv ℝ (moebiusPlane A) (z.re, z.im) (1, 0))‖ ^ 2 +
        ‖L (fderiv ℝ (moebiusPlane A) (z.re, z.im) (0, 1))‖ ^ 2) =
      (A • z).im ^ 2 * (‖L (1, 0)‖ ^ 2 + ‖L (0, 1)‖ ^ 2) := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  let c : ℂ := g.val.det / UpperHalfPlane.denom g z ^ 2
  have hg : 0 < g.val.det := by simp [g]
  have hr := complexCotangent_rotation
    (L.comp (Complex.equivRealProdCLM : ℂ →L[ℝ] Plane)) c
  have hscale : z.im ^ 2 * Complex.normSq c = (A • z).im ^ 2 := by
    change z.im ^ 2 * Complex.normSq c = (g • z).im ^ 2
    rw [UpperHalfPlane.im_smul_eq_div_normSq]
    change z.im ^ 2 * Complex.normSq c =
      (|g.val.det| * z.im / Complex.normSq (UpperHalfPlane.denom g z)) ^ 2
    rw [abs_of_pos hg]
    simp only [c, map_div₀, map_pow, Complex.normSq_ofReal, div_pow]
    ring
  rw [(hasFDerivAt_moebiusPlane A z).fderiv]
  have he1 : (Complex.equivRealProdCLM.symm : Plane →L[ℝ] ℂ) (1, 0) = (1 : ℂ) := by
    apply Complex.ext <;> rfl
  have heI : (Complex.equivRealProdCLM.symm : Plane →L[ℝ] ℂ) (0, 1) = Complex.I := by
    apply Complex.ext <;> rfl
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    one_apply_eq_self, he1, heI, smul_eq_mul, mul_one]
  change z.im ^ 2 * (‖L (Complex.equivRealProdCLM c)‖ ^ 2 +
    ‖L (Complex.equivRealProdCLM (c * Complex.I))‖ ^ 2) = _
  change ‖L (Complex.equivRealProdCLM c)‖ ^ 2 +
    ‖L (Complex.equivRealProdCLM (c * Complex.I))‖ ^ 2 =
      Complex.normSq c * (‖L (1, 0)‖ ^ 2 + ‖L (0, 1)‖ ^ 2) at hr
  rw [hr, ← mul_assoc, hscale]

theorem actual_moebius_weak_density (A : SL(2, ℝ)) (gx gy : Plane → ℂ) (z : ℍ) :
    (A • z).im ^ 2 *
      (‖moebiusWeakGradientX A gx gy ((A • z).re, (A • z).im)‖ ^ 2 +
        ‖moebiusWeakGradientY A gx gy ((A • z).re, (A • z).im)‖ ^ 2) =
      z.im ^ 2 * (‖gx (z.re, z.im)‖ ^ 2 + ‖gy (z.re, z.im)‖ ^ 2) := by
  have h := actual_moebius_cotangent_energy A⁻¹
    (coordinateCotangent (gx (z.re, z.im)) (gy (z.re, z.im))) (A • z)
  simp only [inv_smul_smul] at h
  simpa only [moebiusWeakGradientX, moebiusWeakGradientY, moebiusPlane_actual,
    inv_smul_smul, coordinateCotangent_apply, one_smul, zero_smul, add_zero, zero_add] using h

def actualWeakPieceEnergy (s : Set ℍ) (gx gy : Plane → ℂ) : ℝ≥0∞ :=
  ∫⁻ z in s, ENNReal.ofReal
    (z.im ^ 2 * (‖gx (z.re, z.im)‖ ^ 2 + ‖gy (z.re, z.im)‖ ^ 2)) ∂volume

theorem actual_framed_weak_piece_energy (A : SL(2, ℝ)) (s : Set ℍ) (gx gy : Plane → ℂ) :
    actualWeakPieceEnergy ((fun z : ℍ => A • z) '' s)
      (moebiusWeakGradientX A gx gy) (moebiusWeakGradientY A gx gy) =
      actualWeakPieceEnergy s gx gy := by
  have he : MeasurableEmbedding (fun z : ℍ => A • z) :=
    (Homeomorph.smul A).measurableEmbedding
  have hm : MeasurePreserving (fun z : ℍ => A • z) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ A) volume
  unfold actualWeakPieceEnergy
  rw [← hm.setLIntegral_comp_emb he]
  exact lintegral_congr fun z => congrArg ENNReal.ofReal (actual_moebius_weak_density A gx gy z)

end WP.V5.Stage1.FermiCollar
