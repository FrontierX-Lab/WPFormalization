import Papers.WP.Proof.Local.WeilPetersson.MarkedRepresentations
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.GlobalHyperbolicIsometry

/-! Every actual orientation-preserving PSL action has the precise
jointly continuous lift isotopy used by the original marked Fricke locus. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation

private theorem isotopicToIdentity_trans {f g : ℍ ≃ₜ ℍ}
    (hf : IsotopicToIdentity f) (hg : IsotopicToIdentity g) :
    IsotopicToIdentity (f.trans g) := by
  obtain ⟨F, hF₀, hF₁, hF, hFi⟩ := hf
  obtain ⟨G, hG₀, hG₁, hG, hGi⟩ := hg
  refine ⟨(fun t => (F t).trans (G t)), ?_, ?_, ?_, ?_⟩
  · change (F ⟨0, by norm_num⟩).trans (G ⟨0, by norm_num⟩) = Homeomorph.refl ℍ
    rw [hF₀, hG₀]
    rfl
  · change (F ⟨1, by norm_num⟩).trans (G ⟨1, by norm_num⟩) = f.trans g
    rw [hF₁, hG₁]
  · change Continuous (fun p : IsotopyTime × ℍ => G p.1 (F p.1 p.2))
    exact hG.comp (continuous_fst.prodMk hF)
  · change Continuous (fun p : IsotopyTime × ℍ => (F p.1).symm ((G p.1).symm p.2))
    exact hFi.comp (continuous_fst.prodMk hGi)

private theorem sl_isotopy_of_path (g : IsotopyTime → SL(2, ℝ)) (hg : Continuous g)
    (h₀ : g ⟨0, by norm_num⟩ = 1) :
    IsotopicToIdentity (Homeomorph.smul (α := ℍ) (g ⟨1, by norm_num⟩)) := by
  refine ⟨(fun t => Homeomorph.smul (g t)), ?_, rfl, ?_, ?_⟩
  · change Homeomorph.smul (g ⟨0, by norm_num⟩) = Homeomorph.refl ℍ
    rw [h₀]
    apply Homeomorph.ext
    exact one_smul (SL(2, ℝ))
  · change Continuous (fun p : IsotopyTime × ℍ => g p.1 • p.2)
    exact (hg.comp continuous_fst).smul continuous_snd
  · change Continuous (fun p : IsotopyTime × ℍ => (g p.1)⁻¹ • p.2)
    exact (hg.comp continuous_fst).inv.smul continuous_snd

private theorem frame_I : UpperHalfPlane.I.toSL2R = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [UpperHalfPlane.toSL2R]

private def dilationFrame (c : {x : ℝ // 0 < x}) (t : IsotopyTime) : ℍ :=
  ⟨⟨0, Real.exp (t.val * Real.log c.val)⟩, Real.exp_pos _⟩

private theorem dilationFrame_continuous (c : {x : ℝ // 0 < x}) : Continuous (dilationFrame c) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  have h : Continuous (fun t : IsotopyTime =>
      (Real.exp (t.val * Real.log (c : ℝ)) : ℂ) * Complex.I) := by fun_prop
  convert h using 1
  funext t
  apply Complex.ext
  · change 0 = ((Real.exp (t.val * Real.log c.val) : ℂ) * Complex.I).re
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero]
  · change Real.exp (t.val * Real.log c.val) =
      ((Real.exp (t.val * Real.log c.val) : ℂ) * Complex.I).im
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero]

private theorem dilation_isotopic (c : {x : ℝ // 0 < x}) :
    ∃ e : ℍ ≃ₜ ℍ, (∀ z, e z = c • z) ∧ IsotopicToIdentity e := by
  let g (t : IsotopyTime) := (dilationFrame c t).toSL2R
  have ht := sl_isotopy_of_path g (UpperHalfPlane.continuous_toSL2R.comp
    (dilationFrame_continuous c)) (by
    change (dilationFrame c ⟨0, by norm_num⟩).toSL2R = 1
    rw [show dilationFrame c ⟨0, by norm_num⟩ = UpperHalfPlane.I from by
      apply UpperHalfPlane.ext_re_im <;> simp [dilationFrame]]
    exact frame_I)
  refine ⟨Homeomorph.smul (g ⟨1, by norm_num⟩), fun w => ?_, ht⟩
  apply UpperHalfPlane.coe_injective
  change (((dilationFrame c ⟨1, by norm_num⟩).toSL2R • w : ℍ) : ℂ) = ((c • w : ℍ) : ℂ)
  rw [frame_smul_vertical_center _ _ rfl, UpperHalfPlane.coe_pos_real_smul]
  have h : (dilationFrame c ⟨1, by norm_num⟩).im = c.val := by
    change Real.exp ((1 : ℝ) * Real.log c.val) = c.val
    rw [one_mul, Real.exp_log c.property]
  rw [h, Complex.real_smul]

private def translationFrame (v : ℝ) (t : IsotopyTime) : ℍ :=
  ⟨⟨t.val * v, 1⟩, one_pos⟩

private theorem translationFrame_continuous (v : ℝ) : Continuous (translationFrame v) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  have h : Continuous (fun t : IsotopyTime => ((t.val * v : ℝ) : ℂ) + Complex.I) := by fun_prop
  convert h using 1
  funext t
  apply Complex.ext <;> simp [translationFrame]

private theorem translation_isotopic (v : ℝ) :
    ∃ e : ℍ ≃ₜ ℍ, (∀ z, e z = v +ᵥ z) ∧ IsotopicToIdentity e := by
  let g (t : IsotopyTime) := (translationFrame v t).toSL2R
  have ht := sl_isotopy_of_path g (UpperHalfPlane.continuous_toSL2R.comp
    (translationFrame_continuous v)) (by
    change (translationFrame v ⟨0, by norm_num⟩).toSL2R = 1
    rw [show translationFrame v ⟨0, by norm_num⟩ = UpperHalfPlane.I from by
      apply UpperHalfPlane.ext_re_im <;> simp [translationFrame]]
    exact frame_I)
  refine ⟨Homeomorph.smul (g ⟨1, by norm_num⟩), fun w => ?_, ht⟩
  apply UpperHalfPlane.coe_injective
  let z := translationFrame v ⟨1, by norm_num⟩
  change ((z.toSL2R • w : ℍ) : ℂ) = ((v +ᵥ w : ℍ) : ℂ)
  have hRe : z.re = v := by
    change (1 : ℝ) * v = v
    simp
  have hIm : z.im = 1 := rfl
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_vadd]
  simp [UpperHalfPlane.coe_toSL2R, hRe, hIm, add_comm]

private theorem inversion_isotopic :
    ∃ e : ℍ ≃ₜ ℍ, (∀ z : ℍ, e z = ModularGroup.S • z) ∧ IsotopicToIdentity e := by
  let g (t : IsotopyTime) := Representation.rotation (-(Real.pi / 2) * t.val)
  have hG := sl_isotopy_of_path g (continuous_rotation.comp (continuous_const.mul
    continuous_subtype_val)) (by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g, Representation.rotation])
  refine ⟨Homeomorph.smul (g ⟨1, by norm_num⟩), fun w => ?_, hG⟩
  apply UpperHalfPlane.coe_injective
  change ((g ⟨1, by norm_num⟩ • w : ℍ) : ℂ) = ((ModularGroup.S • w : ℍ) : ℂ)
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [g, Representation.rotation, ModularGroup.S]

/-- Genuine orientation-compatible marking may be postcomposed with any
element of the actual orientation-preserving PSL action. -/
theorem psl_smul_isotopicToIdentity (a : PSL2) :
    IsotopicToIdentity (Homeomorph.smul (α := ℍ) a) := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective a
  by_cases hA : A 1 0 = 0
  · obtain ⟨u, v, he⟩ := UpperHalfPlane.exists_SL2_smul_eq_of_apply_zero_one_eq_zero A hA
    obtain ⟨f, hf, hF⟩ := dilation_isotopic u
    obtain ⟨g, hg, hG⟩ := translation_isotopic v
    have hfg : Homeomorph.smul (α := ℍ) (QuotientGroup.mk A : PSL2) = f.trans g := by
      apply Homeomorph.ext
      intro z
      change A • z = g (f z)
      rw [hf, hg]
      exact congrFun he z
    rw [hfg]
    exact isotopicToIdentity_trans hF hG
  · obtain ⟨u, v, w, he⟩ := UpperHalfPlane.exists_SL2_smul_eq_of_apply_zero_one_ne_zero A hA
    obtain ⟨f, hf, hF⟩ := dilation_isotopic u
    obtain ⟨g, hg, hG⟩ := translation_isotopic v
    obtain ⟨j, hj, hJ⟩ := inversion_isotopic
    obtain ⟨a, ha, hA⟩ := translation_isotopic w
    have hfg : Homeomorph.smul (α := ℍ) (QuotientGroup.mk A : PSL2) =
        ((f.trans g).trans j).trans a := by
      apply Homeomorph.ext
      intro z
      change A • z = a (j (g (f z)))
      rw [hf, hg, hj, ha]
      exact congrFun he z
    rw [hfg]
    exact isotopicToIdentity_trans (isotopicToIdentity_trans (isotopicToIdentity_trans hF hG) hJ) hA

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
