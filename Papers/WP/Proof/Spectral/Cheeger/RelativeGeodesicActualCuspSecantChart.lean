import Papers.WP.Proof.Geometry.ActualCuspAmbientCoordinates
import Papers.WP.Proof.Geometry.ParabolicCylinderCoordinates
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalLiftCoordinates

/-! The real smooth chart of the actual signed parabolic cylinder lifts. -/

noncomputable section
set_option autoImplicit false

open Filter Function Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.V5.Spectral.FilledWeightCocycle

namespace WP.Spectral.RelativeGeodesic

private def cuspVerticalSign (flip : Bool) : ℝ ≃ₜ ℝ :=
  if flip then Homeomorph.neg ℝ else Homeomorph.refl ℝ

private theorem cuspVerticalSign_apply (flip : Bool) (r : ℝ) :
    cuspVerticalSign flip r = if flip then -r else r := by
  cases flip <;> rfl

/-- Physical unwrapped horizontal position and signed logarithmic height
in the original cusp frame. -/
def originalCuspSecantChart (P : SL(2, ℝ)) (flip : Bool) : ℍ ≃ₜ ℂ :=
  ((cuspCoordinates P).trans ((Homeomorph.refl ℝ).prodCongr
    (cuspVerticalSign flip))).trans Complex.equivRealProdCLM.symm.toHomeomorph

@[simp] theorem originalCuspSecantChart_re (P : SL(2, ℝ)) (flip : Bool) (x : ℍ) :
    (originalCuspSecantChart P flip x).re = (P⁻¹ • x).re := rfl

@[simp] theorem originalCuspSecantChart_im (P : SL(2, ℝ)) (flip : Bool) (x : ℍ) :
    (originalCuspSecantChart P flip x).im =
      if flip then -Real.log (P⁻¹ • x).im else Real.log (P⁻¹ • x).im := by
  change cuspVerticalSign flip (Real.log (P⁻¹ • x).im) = _
  exact cuspVerticalSign_apply _ _

theorem originalCuspSecantChart_point (P : SL(2, ℝ)) (flip : Bool) (ell r s : ℝ) :
    originalCuspSecantChart P flip (P • ambientCuspUpper ell (r,s)) =
      ⟨s, if flip then -(ell-r) else ell-r⟩ := by
  apply Complex.ext <;> simp [Real.log_exp]

/-- The original chart's literal inverse writes the requested horizontal
position at the specified physical horocycle. -/
theorem originalCuspSecantChart_inverse_point (P : SL(2, ℝ)) (flip : Bool) (v : ℂ) :
    (originalCuspSecantChart P flip).symm v =
      P • ambientCuspUpper 0 (if flip then v.im else -v.im, v.re) := by
  apply (originalCuspSecantChart P flip).injective
  rw [Homeomorph.apply_symm_apply, originalCuspSecantChart_point]
  cases flip <;> apply Complex.ext <;> simp

theorem originalCuspSecantChart_contDiff_inverse (P : SL(2, ℝ)) (flip : Bool) :
    ContDiff ℝ ∞ (fun v : ℂ => ((originalCuspSecantChart P flip).symm v : ℂ)) := by
  let r (v : ℂ) := if flip then v.im else -v.im
  let d (v : ℂ) := ambientCuspUpper 0 (r v, v.re)
  have hr : ContDiff ℝ ∞ r := by
    cases flip
    · exact Complex.imCLM.contDiff.neg
    · exact Complex.imCLM.contDiff
  have hExp : ContDiff ℝ ∞ (fun v => Real.exp (0-r v)) :=
    Real.contDiff_exp.comp (contDiff_const.sub hr)
  have hd : ContDiff ℝ ∞ (fun v : ℂ => (d v : ℂ)) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (Complex.reCLM.contDiff.prodMk hExp)
  have hP : ContDiff ℝ ∞ (fun v : ℂ => ((P • d v : ℍ) : ℂ)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro v
    exact contDiffAt_moebius_curve P hd.contDiffAt
  rw [show (fun v : ℂ => ((originalCuspSecantChart P flip).symm v : ℂ)) =
      (fun v => ((P • d v : ℍ) : ℂ)) from
        funext (fun v => congrArg UpperHalfPlane.coe (originalCuspSecantChart_inverse_point P flip v))]
  exact hP

theorem originalCuspSecantChart_contDiffAt_upper (P : SL(2, ℝ)) (flip : Bool) (z : ℍ) :
    ContDiffAt ℝ ∞ (fun w : ℂ => originalCuspSecantChart P flip (UpperHalfPlane.ofComplex w)) (z : ℂ) := by
  let U (w : ℂ) := UpperHalfPlane.ofComplex w
  have hId : (fun w : ℂ => (U w : ℂ)) =ᶠ[𝓝 (z : ℂ)] id := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [show U w = (⟨w, hw⟩ : ℍ) from UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    rfl
  have hU : ContDiffAt ℝ ∞ (fun w : ℂ => (U w : ℂ)) (z : ℂ) :=
    contDiffAt_id.congr_of_eventuallyEq hId
  let Q (w : ℂ) := P⁻¹ • U w
  have ha : AnalyticAt ℂ (mobiusComplex P⁻¹) (U (z : ℂ) : ℂ) :=
    UpperHalfPlane.analyticAt_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) (by simp) (U z)
  have hA : ContDiffAt ℂ ∞ (mobiusComplex P⁻¹) (U (z : ℂ) : ℂ) := ha.contDiffAt
  have hQ : ContDiffAt ℝ ∞ (fun w : ℂ => (Q w : ℂ)) (z : ℂ) := by
    simpa only [Function.comp_def, Q, mobiusComplex, UpperHalfPlane.ofComplex_apply] using
      (hA.restrict_scalars ℝ).comp (z : ℂ) hU
  have hRe := Complex.reCLM.contDiff.contDiffAt.comp (z : ℂ) hQ
  have hIm := Complex.imCLM.contDiff.contDiffAt.comp (z : ℂ) hQ
  have hLog := hIm.log (Q z).im_ne_zero
  have hSign : ContDiffAt ℝ ∞ (fun w : ℂ => if flip then -Real.log (Q w).im else Real.log (Q w).im)
      (z : ℂ) := by
    cases flip
    · exact hLog
    · exact hLog.neg
  have h := Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp (z : ℂ) (hRe.prodMk hSign)
  convert h using 1
  funext w
  apply Complex.ext
  · simp [Q, U]
  · simp [Q, U]

theorem originalCuspSecantChart_contDiff_curve (P : SL(2, ℝ)) (flip : Bool)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun s => (q s : ℂ))) :
    ContDiff ℝ ∞ (originalCuspSecantChart P flip ∘ q) := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  have h := (originalCuspSecantChart_contDiffAt_upper P flip (q s)).comp s hq.contDiffAt
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => by
    change originalCuspSecantChart P flip (q t) =
      originalCuspSecantChart P flip (UpperHalfPlane.ofComplex (q t : ℂ))
    rw [UpperHalfPlane.ofComplex_apply]))

@[simp] theorem originalCuspSecantChart_deck_add (P γ : SL(2, ℝ)) (flip : Bool) (q : ℝ)
    (hform : WP.Geometry.HyperbolicMargulis.inFrame P γ =
        WP.Geometry.HyperbolicModel.Axial.AxisClassification.unipotent q ∨
      WP.Geometry.HyperbolicMargulis.inFrame P γ =
        -WP.Geometry.HyperbolicModel.Axial.AxisClassification.unipotent q) (z : ℍ) :
    originalCuspSecantChart P flip (γ • z) =
      originalCuspSecantChart P flip z + (q : ℂ) := by
  have h := cuspCoordinates_smul P γ q hform z
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  apply Complex.ext
  · change (P⁻¹ • γ • z).re = (P⁻¹ • z).re + q at h₁
    simpa only [originalCuspSecantChart_re, Complex.add_re, Complex.ofReal_re] using h₁
  · have hHeight : Real.log (P⁻¹ • (γ • z)).im = Real.log (P⁻¹ • z).im := h₂
    simp only [Complex.add_im, Complex.ofReal_im, add_zero, originalCuspSecantChart_im, hHeight]

private theorem surjective_of_continuous_add_one {f : ℝ → ℝ} (hf : Continuous f)
    (hStep : ∀ t, f (t + 1) = f t + 1) : Surjective f := by
  have hInt (n : ℤ) : f n = f 0 + n := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      push_cast at ih ⊢
      rw [hStep, ih]
      ring
    | pred n ih =>
      have h := hStep (-(n : ℝ) - 1)
      rw [sub_add_cancel] at h
      push_cast at ih ⊢
      linarith only [h, ih]
  intro y
  let n : ℤ := ⌊y - f 0⌋
  have hLower : (n : ℝ) ≤ y - f 0 := Int.floor_le _
  have hUpper : y - f 0 < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have hy : y ∈ Icc (f n) (f ((n : ℝ) + 1)) := by
    rw [hStep, hInt]
    exact ⟨by linarith only [hLower], by linarith only [hUpper]⟩
  obtain ⟨t, _, h⟩ := intermediate_value_Icc (le_add_of_nonneg_right zero_le_one)
    hf.continuousOn hy
  exact ⟨t, h⟩

/-- A complete lift with a nonzero original parabolic period attains every
unwrapped horizontal position, for either sign of the deck displacement. -/
theorem originalCuspSecantChart_deck_angle_surjective (P γ : SL(2, ℝ)) (flip : Bool)
    (shift : ℝ) (hShift : shift ≠ 0)
    (hform : WP.Geometry.HyperbolicMargulis.inFrame P γ =
        WP.Geometry.HyperbolicModel.Axial.AxisClassification.unipotent shift ∨
      WP.Geometry.HyperbolicMargulis.inFrame P γ =
        -WP.Geometry.HyperbolicModel.Axial.AxisClassification.unipotent shift)
    (q : ℝ → ℍ) (hq : Continuous q) (hDeck : ∀ t, q (t + 1) = γ • q t) :
    Surjective (fun t => (originalCuspSecantChart P flip (q t)).re) := by
  let e := originalCuspSecantChart P flip
  let f (t : ℝ) := (e (q t)).re / shift
  have hf : Continuous f := (Complex.continuous_re.comp (e.continuous.comp hq)).div_const _
  have hStep (t : ℝ) : f (t + 1) = f t + 1 := by
    change (e (q (t + 1))).re / shift = (e (q t)).re / shift + 1
    rw [hDeck, originalCuspSecantChart_deck_add P γ flip shift hform,
      Complex.add_re, Complex.ofReal_re, add_div, div_self hShift]
  intro x
  obtain ⟨t, ht⟩ := surjective_of_continuous_add_one hf hStep (x / shift)
  exact ⟨t, (div_left_inj' hShift).mp ht⟩

/-- Level placement on one full deck period determines the exact range of
the entire original lift as the prescribed physical horocycle. -/
theorem originalCuspSecantChart_range_of_period_level (P γ : SL(2, ℝ)) (flip : Bool)
    (shift : ℝ) (hShift : shift ≠ 0)
    (hform : WP.Geometry.HyperbolicMargulis.inFrame P γ =
        WP.Geometry.HyperbolicModel.Axial.AxisClassification.unipotent shift ∨
      WP.Geometry.HyperbolicMargulis.inFrame P γ =
        -WP.Geometry.HyperbolicModel.Axial.AxisClassification.unipotent shift)
    (q : ℝ → ℍ) (hq : Continuous q) (hDeck : ∀ t, q (t + 1) = γ • q t)
    (A level : ℝ)
    (hLevel : ∀ t ∈ Ico A (A + 1), (originalCuspSecantChart P flip (q t)).im = level) :
    range q = range (fun s : ℝ => P • ambientCuspUpper 0 (if flip then level else -level, s)) := by
  let e := originalCuspSecantChart P flip
  let θ (t : ℝ) := (e (q t)).re
  have hPeriod : Function.Periodic (fun t => (e (q t)).im) 1 := by
    intro t
    change (e (q (t + 1))).im = (e (q t)).im
    rw [hDeck, originalCuspSecantChart_deck_add P γ flip shift hform,
      Complex.add_im, Complex.ofReal_im, add_zero]
  have hOn (t : ℝ) : q t = P • ambientCuspUpper 0 (if flip then level else -level, θ t) := by
    have hFlat : (e (q t)).im = level := by
      obtain ⟨u, hu, hEq⟩ := hPeriod.exists_mem_Ico zero_lt_one t A
      exact hEq.trans (hLevel u hu)
    have hCoordinates : e (q t) = ⟨θ t, level⟩ := Complex.ext rfl hFlat
    rw [← originalCuspSecantChart_inverse_point P flip ⟨θ t, level⟩]
    change q t = e.symm ⟨θ t, level⟩
    rw [← hCoordinates, e.symm_apply_apply]
  have hSurj := originalCuspSecantChart_deck_angle_surjective P γ flip shift hShift hform
    q hq hDeck
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨θ t, (hOn t).symm⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨t, ht⟩ := hSurj s
    exact ⟨t, ht ▸ hOn t⟩

end WP.Spectral.RelativeGeodesic
