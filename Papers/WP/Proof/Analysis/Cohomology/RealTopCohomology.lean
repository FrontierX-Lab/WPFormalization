import Papers.WP.Proof.Analysis.Cohomology.ComplexTopCohomology
import Papers.WP.Proof.Analysis.Cohomology.RealPairing

/-! The genuine real-valued H2 quotient and its actual integration isomorphism. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveH2Construction
open ProjectiveDeRham ProjectiveWedge ProjectiveStokes ProjectiveRealCohomology

 def realAtlasForms (n : ℕ) : Submodule ℝ (atlasForms n) where
  carrier := {a | conjugateForm n a = a}
  zero_mem' := map_zero _
  add_mem' {a b} ha hb := by
    change conjugateForm n (a + b) = a + b
    rw [map_add, ha, hb]
  smul_mem' r a ha := by
    change conjugateForm n (r • a) = r • a
    rw [map_smul, ha]

 instance realAtlasForms_addCommGroup (n : ℕ) : AddCommGroup (realAtlasForms n) :=
  (realAtlasForms n).addCommGroup

 def realAtlasDifferential (n : ℕ) : realAtlasForms n →ₗ[ℝ] realAtlasForms (n + 1) where
  toFun a := ⟨atlasDifferential n a.val, by
    change conjugateForm (n + 1) (atlasDifferential n a.val) = atlasDifferential n a.val
    rw [conjugateForm_differential, a.property]⟩
  map_add' a b := Subtype.ext (map_add (atlasDifferential n) a.val b.val)
  map_smul' r a := Subtype.ext (map_smul (atlasDifferential n) r a.val)

 def realExactTwoForms : Submodule ℝ (realAtlasForms 2) := (realAtlasDifferential 1).range
 abbrev RealProjectiveH2 := realAtlasForms 2 ⧸ realExactTwoForms
 def realTwoClass : realAtlasForms 2 →ₗ[ℝ] RealProjectiveH2 := realExactTwoForms.mkQ

 def realTopIntegral : realAtlasForms 2 →ₗ[ℝ] ℝ where
  toFun w := (projectiveIntegral w.val).re
  map_add' a b := by
    change (projectiveIntegral (a.val + b.val)).re = _
    rw [map_add]
    rfl
  map_smul' r a := by
    change (projectiveIntegral (r • a.val)).re = _
    rw [map_smul]
    exact Complex.smul_re r _

 theorem realTopIntegral_complex (w : realAtlasForms 2) :
    (realTopIntegral w : ℂ) = projectiveIntegral w.val := by
  apply Complex.conj_eq_iff_re.mp
  exact Complex.conj_eq_iff_im.mpr (integral_real_of_real_form w.val w.property)

 theorem real_integral_zero_exact (w : realAtlasForms 2) (hw : realTopIntegral w = 0) :
    ∃ a : realAtlasForms 1, realAtlasDifferential 1 a = w := by
  have hc : projectiveIntegral w.val = 0 := by rw [← realTopIntegral_complex, hw, Complex.ofReal_zero]
  obtain ⟨a, ha⟩ := integral_zero_exact w.val hc
  let ar : realAtlasForms 1 := ⟨(1/2:ℝ) • (a + conjugateForm 1 a), by
    change conjugateForm 1 ((1/2:ℝ) • (a + conjugateForm 1 a)) = (1/2:ℝ) • (a + conjugateForm 1 a)
    rw [map_smul, map_add, conjugateForm_involutive]
    congr 1
    exact add_comm _ _⟩
  refine ⟨ar, ?_⟩
  apply Subtype.ext
  change atlasDifferential 1 ((1/2:ℝ) • (a + conjugateForm 1 a)) = w.val
  rw [map_smul, map_add, ← conjugateForm_differential, ha, w.property, ← two_smul ℝ w.val, smul_smul]
  norm_num

 def realTopPairing : RealProjectiveH2 →ₗ[ℝ] ℝ :=
  realExactTwoForms.liftQ realTopIntegral (by
    rintro w ⟨a, rfl⟩
    change (projectiveIntegral (atlasDifferential 1 a.val)).re = 0
    rw [projective_stokes, Complex.zero_re])

@[simp] theorem realTopPairing_class (w : realAtlasForms 2) : realTopPairing (realTwoClass w) = realTopIntegral w := rfl

 theorem realTwoClass_eq_zero_iff (w : realAtlasForms 2) : realTwoClass w = 0 ↔ realTopIntegral w = 0 := by
  constructor
  · intro h
    have he := congrArg realTopPairing h
    rwa [map_zero] at he
  · intro h
    change Submodule.Quotient.mk w = 0
    apply (Submodule.Quotient.mk_eq_zero realExactTwoForms).mpr
    exact real_integral_zero_exact w h

 theorem realTopPairing_injective : Function.Injective realTopPairing := by
  have hz : ∀ x : RealProjectiveH2, realTopPairing x = 0 → x = 0 := by
    intro x hx
    obtain ⟨w, rfl⟩ := realExactTwoForms.mkQ_surjective x
    exact (realTwoClass_eq_zero_iff w).mpr hx
  intro x y h
  exact sub_eq_zero.mp (hz (x - y) (by rw [map_sub, h, sub_self]))

 def normalizedRealTwoForm : realAtlasForms 2 := ⟨normalizedCurvatureForm, normalizedCurvatureForm_real⟩
 def normalizedRealTwoClass : RealProjectiveH2 := realTwoClass normalizedRealTwoForm

 theorem realTopIntegral_normalized : realTopIntegral normalizedRealTwoForm = 1 := by
  change (projectiveIntegral normalizedCurvatureForm).re = 1
  rw [normalizedCurvatureForm_actual_integral, Complex.one_re]

 theorem realTopPairing_surjective : Function.Surjective realTopPairing := by
  intro r
  refine ⟨r • normalizedRealTwoClass, ?_⟩
  rw [map_smul]
  change r • realTopIntegral normalizedRealTwoForm = r
  rw [realTopIntegral_normalized, smul_eq_mul, mul_one]

/-- The full genuine real H2 is identified with ℝ by the actual integral. -/
 def realProjectiveH2IntegralEquiv : RealProjectiveH2 ≃ₗ[ℝ] ℝ :=
  LinearEquiv.ofBijective realTopPairing ⟨realTopPairing_injective, realTopPairing_surjective⟩

@[simp] theorem realProjectiveH2IntegralEquiv_apply (x : RealProjectiveH2) :
    realProjectiveH2IntegralEquiv x = realTopPairing x := rfl

 theorem realTopClass_eq_integral_curvature (w : realAtlasForms 2) :
    realTwoClass w = realTopIntegral w • normalizedRealTwoClass := by
  apply realTopPairing_injective
  rw [map_smul]
  change realTopIntegral w = realTopIntegral w • realTopIntegral normalizedRealTwoForm
  rw [realTopIntegral_normalized, smul_eq_mul, mul_one]

end WP.Geometry.ProjectiveH2Construction
