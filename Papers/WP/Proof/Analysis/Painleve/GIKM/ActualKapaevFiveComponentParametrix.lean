import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentResidual
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevMixedCircleBoundary
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevShiftedSpectralMatching

/-! The literal inner and outer spectral frames under the physical residual jumps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix Set Filter MeasureTheory AddCircle ActualAiry PainleveInfinityActual
open PainleveKapaevActual PainleveVerticalActual PainlevePhaseInverseActual

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle

/-- Before multiplication by the correction, the exterior frame uses the original shifted phase. -/
def kapaevFiveComponentBareFrame (a : ℝ) (z : ℂ) : Mat2 :=
  branchGauge (z + 2 * (a : ℂ)) * phaseDiagonal (kapaevG a z)

/-- The common frame uses the Airy model only inside the physical matching circle. -/
def kapaevFiveComponentParametrix (a ρ : ℝ) (z : ℂ) : Mat2 :=
  if ‖z + 2 * (a : ℂ)‖ < a * ρ then kapaevStraightAiryLocalR a (z + 2 * (a : ℂ))
  else kapaevFiveComponentBareFrame a z

theorem kapaevFiveComponentParametrix_eq_bare {a ρ : ℝ} {z : ℂ}
    (hz : a * ρ ≤ ‖z + 2 * (a : ℂ)‖) :
    kapaevFiveComponentParametrix a ρ z = kapaevFiveComponentBareFrame a z := ite_eq_right (not_lt.mpr hz)

theorem kapaevFiveComponentParametrix_eq_straightAiry {a ρ : ℝ} {z : ℂ}
    (hz : ‖z + 2 * (a : ℂ)‖ < a * ρ) :
    kapaevFiveComponentParametrix a ρ z = kapaevStraightAiryLocalR a (z + 2 * (a : ℂ)) := ite_eq_left hz

theorem kapaevFiveComponentBareFrame_det {a : ℝ} {z : ℂ} (hz : z + 2 * (a : ℂ) ≠ 0) :
    (kapaevFiveComponentBareFrame a z).det = -1 := by
  rw [kapaevFiveComponentBareFrame, Matrix.det_mul, branchGauge_det hz, phaseDiagonal_det, mul_one]

private lemma bareFrame_leftInverse {a : ℝ} {z : ℂ} (hz : z + 2 * (a : ℂ) ≠ 0) :
    (phaseDiagonal (-kapaevG a z) * branchGaugeInv (z + 2 * (a : ℂ))) *
      kapaevFiveComponentBareFrame a z = 1 := by
  unfold kapaevFiveComponentBareFrame
  rw [mul_assoc, ← mul_assoc (branchGaugeInv _) (branchGauge _) _, (branchGauge_inverse hz).1,
    one_mul, (phaseDiagonal_inverse _).2]

theorem kapaevFiveComponentResidual_circle_transports_parametrix {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (σ : ℂ) :
    ∀ᵐ θ ∂angularMeasure,
      let u := kapaevMatchingCircleDisplacement (a * ρ) θ
      let z := u - 2 * (a : ℂ)
      (1 + Matrix.of (fun i j => ((kapaevFiveComponentPhysicalDensity h
        (kapaevFiveComponentResidualDensity h σ i j)).1.1.1 θ))) * kapaevStraightAiryLocalR a u =
        kapaevFiveComponentBareFrame a z := by
  have hR := mul_pos h.positiveScale h.positiveRadius
  have hCircle : ∀ᵐ θ ∂angularMeasure, ∀ i j, kapaevStraightCircleResidualDensity h i j θ =
      kapaevStraightCircleResidualEntry a ρ i j θ :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => kapaevStraightCircleResidualDensity_ae h i j
  filter_upwards [hCircle, ae_kapaevMatchingCircleDisplacement_sector h.positiveScale hR,
    ae_kapaevMatchingCircleDisplacement_straight_sector hR] with θ hθ hC hS
  let u := kapaevMatchingCircleDisplacement (a * ρ) θ
  let z := u - 2 * (a : ℂ)
  let L := kapaevStraightAiryLocalR a u
  let M := kapaevStraightAiryMatch a u
  let P := kapaevFiveComponentBareFrame a z
  have hu : z + 2 * (a : ℂ) = u := sub_add_cancel _ _
  have huN : ‖u‖ ≤ a := (norm_kapaevMatchingCircleDisplacement hR.le θ).trans_le
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h.radiusLeOne h.positiveScale.le)
  have hDet : M.det = 1 := det_kapaevStraightAiryMatch h.positiveScale hC.1 huN hS hC.2
  have hM : M * P = L := by
    have hz : z + 2 * (a : ℂ) ≠ 0 := by rw [hu]; exact slitPlane_ne_zero hC.1
    have h := bareFrame_leftInverse (a := a) (z := z) hz
    change L * (phaseDiagonal (-kapaevG a z) * branchGaugeInv u) * P = L
    rw [mul_assoc, ← hu, h, mul_one]
  have hW : Matrix.of (fun i j => ((kapaevFiveComponentPhysicalDensity h
        (kapaevFiveComponentResidualDensity h σ i j)).1.1.1 θ)) = M.adjugate - 1 := by
    ext i j
    exact hθ i j
  change (1 + Matrix.of (fun i j => ((kapaevFiveComponentPhysicalDensity h
      (kapaevFiveComponentResidualDensity h σ i j)).1.1.1 θ))) * L = P
  rw [hW, show 1 + (M.adjugate - 1) = M.adjugate by abel, ← hM, ← mul_assoc,
    Matrix.adjugate_mul, hDet, one_smul, one_mul]

theorem kapaevFiveComponentResidual_saddle_transports_parametrix {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (σ : ℂ) :
    ∀ᵐ q ∂(volume : Measure ℝ),
      (1 + Matrix.of (fun i j => ((kapaevFiveComponentPhysicalDensity h
        (kapaevFiveComponentResidualDensity h σ i j)).1.2 q))) *
        kapaevFiveComponentBareFrame a (saddleContour a q) =
      kapaevFiveComponentBareFrame a (saddleContour a q) * upperStokes (if q < 0 then σ - I else σ) := by
  have hRows := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    kapaevFiveComponentResidualDensity_saddle_ae h σ i j
  filter_upwards [hRows] with q hq
  let s := if q < 0 then σ - I else σ
  have hW : Matrix.of (fun i j => ((kapaevFiveComponentPhysicalDensity h
      (kapaevFiveComponentResidualDensity h σ i j)).1.2 q)) =
      (s / 2 * exp (2 * kapaevG a (saddleContour a q))) • kapaevVariableSaddleMatrix a q := by
    ext i j
    rw [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show ((kapaevFiveComponentPhysicalDensity h
       (kapaevFiveComponentResidualDensity h σ i j)).1.2 q) = _ from hq i j]
    unfold s saddleJumpExponential
    ring
  rw [hW]
  exact kapaevVariableSaddleJump_mul_gauge h.positiveScale q s

theorem kapaevFiveComponentResidual_positive_transports_parametrix {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (σ : ℂ) :
    ∀ᵐ s ∂kapaevPositiveAiryTailMeasure ρ,
      (1 + Matrix.of (fun i j => ((kapaevFiveComponentPhysicalDensity h
        (kapaevFiveComponentResidualDensity h σ i j)).2 s))) *
        kapaevFiveComponentBareFrame a (kapaevPositiveAiryTailPoint a ρ s) =
      kapaevFiveComponentBareFrame a (kapaevPositiveAiryTailPoint a ρ s) * upperStokes I := by
  have hRows := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    kapaevFiveComponentResidualDensity_positive_ae h σ i j
  filter_upwards [hRows, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs hMem
  let z := kapaevPositiveAiryTailPoint a ρ s
  let u := ((a * (ρ + s) : ℝ) : ℂ)
  have hzu : z + 2 * (a : ℂ) = u := by dsimp only [z, u]; rw [kapaevPositiveAiryTailPoint_eq, sub_add_cancel]
  have hR : 0 < a * (ρ + s) := mul_pos h.positiveScale (add_pos h.positiveRadius hMem.1)
  have hInv := bareFrame_leftInverse (a := a) (z := z) (by rw [hzu]; exact ofReal_ne_zero.mpr hR.ne')
  have hW : Matrix.of (fun i j => ((kapaevFiveComponentPhysicalDensity h
      (kapaevFiveComponentResidualDensity h σ i j)).2 s)) =
      (I / 2 * exp (2 * kapaevG a z)) • kapaevShiftedUpperMatrix u := by
    ext i j
    rw [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show ((kapaevFiveComponentPhysicalDensity h
       (kapaevFiveComponentResidualDensity h σ i j)).2 s) = _ from hs i j]
    change (I / 2 * kapaevShiftedUpperMatrix u i j) * exp (2 * kapaevG a z) = _
    ring
  rw [hW, ← kapaevPositiveAiryTailJump_conjugation (a := a) (ρ := ρ) (s := s) hR]
  unfold kapaevFiveComponentBareFrame at hInv ⊢
  change _ = (branchGauge (z + 2 * (a : ℂ)) * phaseDiagonal (kapaevG a z)) * upperStokes I
  rw [hzu] at hInv ⊢
  rw [mul_assoc (_ * upperStokes I), hInv, mul_one]

private lemma kapaevExteriorDisplacement_mem_slitPlane {a ε r : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hr : 0 < r) : kapaevExteriorDisplacement a ε r ∈ slitPlane := by
  have hD : kapaevExteriorDisplacement a ε r =
      ((a * r : ℝ) : ℂ) * kapaevAiryLeftHalfDirection ε ^ 2 := by
    unfold kapaevExteriorDisplacement kapaevAiryScaledLeftRay
    push_cast
    ring
  have him : (kapaevExteriorDisplacement a ε r).im = a * r * (ε * Real.sqrt 3 / 2) := by
    rw [hD, Complex.im_ofReal_mul, pow_two]
    norm_num [kapaevAiryLeftHalfDirection, Complex.mul_im, Complex.mul_re] <;> ring <;> simp
  have hε0 : ε ≠ 0 := by intro he; rw [he] at hε; norm_num at hε
  right
  rw [him]
  exact mul_ne_zero (mul_pos ha hr).ne' (div_ne_zero
    (mul_ne_zero hε0 (Real.sqrt_pos.mpr (by norm_num)).ne') (by norm_num))

private lemma kapaevExterior_transports_bareFrame {a ε r : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hr : 0 < r) :
    let z := kapaevAiryScaledLeftRay a ε r
    (1 + kapaevPhysicalExteriorJump a ε r 0 (kapaevExteriorStokesResidual I)) *
      kapaevFiveComponentBareFrame a z = kapaevFiveComponentBareFrame a z * lowerStokes I := by
  intro z
  have hu := kapaevExteriorDisplacement_mem_slitPlane ha hε hr
  have hD : kapaevExteriorDisplacement a ε r = z + 2 * (a : ℂ) := rfl
  have hInv := bareFrame_leftInverse (a := a) (z := z) (hD ▸ slitPlane_ne_zero hu)
  rw [← kapaevExteriorStokesJump_conjugation a ε r I hu, hD]
  change ((kapaevFiveComponentBareFrame a z * lowerStokes I) *
      (phaseDiagonal (-kapaevG a z) * branchGaugeInv (z + 2 * (a : ℂ)))) *
      kapaevFiveComponentBareFrame a z = _
  rw [mul_assoc, hInv, mul_one]

/-- Both outward left residuals multiply the bare frame by the literal lower Stokes factor. -/
theorem kapaevFiveComponentResidual_left_transports_parametrix {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (σ : ℂ) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      let zP := kapaevAiryScaledLeftRay a 1 (ρ + s)
      let zN := kapaevAiryScaledLeftRay a (-1) (ρ + s)
      (1 + Matrix.of (fun i j => ((kapaevFiveComponentPhysicalDensity h
        (kapaevFiveComponentResidualDensity h σ i j)).1.1.2.1 s))) * kapaevFiveComponentBareFrame a zP =
        kapaevFiveComponentBareFrame a zP * lowerStokes I ∧
      (1 + Matrix.of (fun i j => ((kapaevFiveComponentPhysicalDensity h
        (kapaevFiveComponentResidualDensity h σ i j)).1.1.2.2 s))) * kapaevFiveComponentBareFrame a zN =
        kapaevFiveComponentBareFrame a zN * lowerStokes I := by
  let f i j := (kapaevFiveComponentResidualDensity h σ i j).1
  let D := kapaevExteriorStokesResidual I
  have hAP : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ∀ i j,
      (kapaevMixedPhysicalDensity h (f i j)).1.2.1 s =
        kapaevPhysicalExteriorJump a 1 (ρ + s) 0 D i j := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => by
    filter_upwards [kapaevMixedPhysicalDensity_rayPos_ae h (f i j),
      kapaevExteriorResidualDensity_ae h.large (ε := 1) (by norm_num) h.positiveRadius h.physicalRadius 0 D i j]
      with s hS hE
    change (kapaevMixedPhysicalDensity h (f i j)).1.2.1 s = _ at hS
    change (f i j).1.2.1 s = _ at hE
    rw [hS, hE, kapaevExteriorResidualEntry, ← kapaevPhysicalExteriorHalfJump_restore, Matrix.smul_apply,
      smul_eq_mul, mul_comm]
  have hAN : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ∀ i j,
      (kapaevMixedPhysicalDensity h (f i j)).1.2.2 s =
        kapaevPhysicalExteriorJump a (-1) (ρ + s) 0 D i j := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => by
    filter_upwards [kapaevMixedPhysicalDensity_rayNeg_ae h (f i j),
      kapaevExteriorResidualDensity_ae h.large (ε := -1) (by norm_num) h.positiveRadius h.physicalRadius 0 D i j]
      with s hS hE
    change (kapaevMixedPhysicalDensity h (f i j)).1.2.2 s = _ at hS
    change (f i j).1.2.2 s = _ at hE
    rw [hS, hE, kapaevExteriorResidualEntry, ← kapaevPhysicalExteriorHalfJump_restore, Matrix.smul_apply,
      smul_eq_mul, mul_comm]
  filter_upwards [hAP, hAN, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi]
    with s hsP hsN hs
  have hs' : 0 < s := hs
  have hP : (Matrix.of (fun i j => (kapaevMixedPhysicalDensity h (f i j)).1.2.1 s)) =
      kapaevPhysicalExteriorJump a 1 (ρ + s) 0 D := by ext i j; exact hsP i j
  have hN : (Matrix.of (fun i j => (kapaevMixedPhysicalDensity h (f i j)).1.2.2 s)) =
      kapaevPhysicalExteriorJump a (-1) (ρ + s) 0 D := by ext i j; exact hsN i j
  constructor
  · change (1 + Matrix.of (fun i j => (kapaevMixedPhysicalDensity h (f i j)).1.2.1 s)) * _ = _
    rw [hP]
    exact kapaevExterior_transports_bareFrame h.positiveScale (by norm_num) (add_pos h.positiveRadius hs')
  · change (1 + Matrix.of (fun i j => (kapaevMixedPhysicalDensity h (f i j)).1.2.2 s)) * _ = _
    rw [hN]
    exact kapaevExterior_transports_bareFrame h.positiveScale (by norm_num) (add_pos h.positiveRadius hs')

end WP.Analysis.PainleveKapaevSaddleActual
