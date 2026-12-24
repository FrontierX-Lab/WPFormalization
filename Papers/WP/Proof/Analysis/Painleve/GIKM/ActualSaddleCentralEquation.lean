import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleJoinedModeEquation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleSteepestMonotonicity

/-! On the central segment the original shifted branch gauge stays regular at the double node. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Set PainleveInfinityActual PainleveKapaevActual
open PainleveSpectralConeActual PainleveVerticalActual PainleveLowerActual PainleveSpectralParameter
open scoped Topology Matrix.Norms.Elementwise

/-- The finite original arm, from the first tail point to the double saddle. -/
def saddleCentralPath (a σ t : ℝ) : ℂ := saddleContour a (-σ * (1 - t))

def saddleCentralVelocity (a σ t : ℝ) : ℂ :=
  (σ : ℂ) * saddleContourDeriv a (-σ * (1 - t))

def originalSaddleCentralPhaseDerivative (a σ t : ℝ) : ℂ :=
  saddleCentralVelocity a σ t * saddleSpectralModelEigenvalue a (saddleCentralPath a σ t)

def originalSaddleCentralGaugeResidual (a : ℝ) (z : ℂ) : Mat2 :=
  branchGaugeInv (z + 2 * a) * actualSaddleLaxResidual 0 a z * branchGauge (z + 2 * a) -
    (1 / (4 * (z + 2 * (a : ℂ)))) • sigma1

def originalSaddleCentralResidual (a σ t : ℝ) : Mat2 :=
  saddleCentralVelocity a σ t • originalSaddleCentralGaugeResidual a (saddleCentralPath a σ t)

def originalSaddleCentralMatrix (a σ t : ℝ) : Mat2 :=
  let x := -6 * (a : ℂ) ^ 2
  let z := saddleCentralPath a σ t
  let F := if σ = 1 then actualEntireMatrix 0 x else actualLowerEntireMatrix 0 x
  exp (-kapaevG a z) • (branchGaugeInv (z + 2 * (a : ℂ)) * F z)

theorem saddleCentralPath_shift_mem_slit {a σ t : ℝ} (ha : 0 < a) :
    saddleCentralPath a σ t + 2 * (a : ℂ) ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  left
  have h := saddleContour_re_lower ha (-σ * (1 - t))
  simp only [saddleCentralPath, add_re, Complex.mul_re, re_ofNat, ofReal_re, im_ofNat,
    ofReal_im, mul_zero, sub_zero]
  linarith

theorem saddleCentralPath_hasDerivAt (a σ t : ℝ) :
    HasDerivAt (saddleCentralPath a σ) (saddleCentralVelocity a σ t) t := by
  have hLine : HasDerivAt (fun s : ℝ => -σ * (1 - s)) σ t := by
    simpa only [id_eq, mul_neg, mul_one, neg_neg] using
      ((hasDerivAt_id t).const_sub 1).const_mul (-σ)
  exact (saddleContour_hasDerivAt a (-σ * (1 - t))).scomp t hLine

/-- Backward motion toward the double turning point gives a dissipative second column component. -/
theorem originalSaddleCentral_phase_derivative_nonneg {a σ t : ℝ} (ha : 0 < a)
    (hσ : σ = 1 ∨ σ = -1) (ht : t ≤ 1) :
    0 ≤ (originalSaddleCentralPhaseDerivative a σ t).re := by
  let G (s : ℝ) := (kapaevG a (saddleCentralPath a σ s)).re
  have hMon : MonotoneOn G (Iic 1) := by
    intro s hs r hr hsr
    have hNegDir : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
    have h := kapaevG_saddle_arm_steepest_secant ha (sub_nonneg.mpr hr)
      (sub_le_sub_left hsr 1) hNegDir
    have hn : 0 ≤ (288 / 5 : ℝ) * saddleScale a * (1 - r) ^ 4 * ((1 - s) - (1 - r)) :=
      mul_nonneg (by unfold saddleScale; positivity) (sub_nonneg.mpr (sub_le_sub_left hsr 1))
    exact sub_nonneg.mp (hn.trans h)
  have h := (kapaevG_hasDerivAt_saddle a (saddleCentralPath_shift_mem_slit (σ := σ) (t := t) ha)).scomp
    t (saddleCentralPath_hasDerivAt a σ t)
  have hg : HasDerivAt G (originalSaddleCentralPhaseDerivative a σ t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  rw [← hg.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic 1 t ht)]
  exact hMon.derivWithin_nonneg

private theorem original_saddle_central_inverse_equation (a : ℝ) {z : ℂ}
    (hz : z + 2 * (a : ℂ) ∈ slitPlane) :
    let B := fun w : ℂ => branchGaugeInv (w + 2 * (a : ℂ))
    let P := (1 / (4 * (z + 2 * (a : ℂ)))) • sigma1
    HasDerivAt B (-P * B z) z := by
  let B := fun w : ℂ => branchGaugeInv (w + 2 * (a : ℂ))
  let M := fun w : ℂ => branchGauge (w + 2 * (a : ℂ))
  let P : Mat2 := (1 / (4 * (z + 2 * (a : ℂ)))) • sigma1
  have hShift : HasDerivAt (fun w : ℂ => w + 2 * (a : ℂ)) 1 z := (hasDerivAt_id z).add_const _
  have hB' : DifferentiableAt ℂ (branchGaugeInv ∘ fun w : ℂ => w + 2 * (a : ℂ)) z :=
    (branchGaugeInv_differentiableAt hz).comp z hShift.differentiableAt
  have hB : DifferentiableAt ℂ B z := hB'
  have hgM : DifferentiableAt ℂ branchGauge (z + 2 * (a : ℂ)) :=
    (branchGauge_hasDerivAt hz).differentiableAt
  have hM' : DifferentiableAt ℂ (branchGauge ∘ fun w : ℂ => w + 2 * (a : ℂ)) z :=
    hgM.comp z hShift.differentiableAt
  have hM : DifferentiableAt ℂ M z := hM'
  have hIdentity : (fun w => B w * M w) =ᶠ[𝓝 z] fun _ => (1 : Mat2) := by
    have hz0 : z + 2 * (a : ℂ) ≠ 0 := slitPlane_ne_zero hz
    filter_upwards [hShift.continuousAt.tendsto.eventually_ne hz0] with w hw
    exact (branchGauge_inverse hw).1
  have hD := (mat2_hasDerivAt_mul hB.hasDerivAt hM.hasDerivAt).unique
    ((hasDerivAt_const z (1 : Mat2)).congr_of_eventuallyEq hIdentity)
  have hCalc : B z * deriv M z = P := saddleBranchGauge_log_derivative a hz
  have hDiff : deriv B z * M z = -P := by
    have hD' : deriv B z * M z + B z * deriv M z = 0 := hD
    rw [hCalc] at hD'
    calc
      _ = (deriv B z * M z + P) - P := by abel
      _ = _ := by rw [hD', zero_sub]
  apply hB.hasDerivAt.congr_deriv
  have hh := congrArg (fun T : Mat2 => T * B z) hDiff
  change (deriv B z * M z) * B z = -P * B z at hh
  rw [mul_assoc, (branchGauge_inverse (slitPlane_ne_zero hz)).2, mul_one] at hh
  exact hh

private theorem original_saddle_central_normalized_equation (a : ℝ) {z : ℂ} {F : ℂ → Mat2}
    (hz : z + 2 * (a : ℂ) ∈ slitPlane)
    (hF : HasDerivAt F (actualLaxA 0 z (-6 * (a : ℂ) ^ 2) * F z) z) :
    let N := fun w => exp (-kapaevG a w) • (branchGaugeInv (w + 2 * (a : ℂ)) * F w)
    let D := saddleSpectralModelEigenvalue a z
    HasDerivAt N ((D • (sigma3 - 1) + originalSaddleCentralGaugeResidual a z) * N z) z := by
  let B := fun w : ℂ => branchGaugeInv (w + 2 * (a : ℂ))
  let P : Mat2 := (1 / (4 * (z + 2 * (a : ℂ)))) • sigma1
  let M := fun w => B w * F w
  let D := saddleSpectralModelEigenvalue a z
  let E := exp (-kapaevG a z)
  let R := originalSaddleCentralGaugeResidual a z
  have hB := original_saddle_central_inverse_equation a hz
  have hG := kapaevG_hasDerivAt_saddle a hz
  have hCoeff := actual_saddle_gauge_coefficient 0 a hz
  have hCoeff' : B z * actualLaxA 0 z (-6 * (a : ℂ) ^ 2) * branchGauge (z + 2 * (a : ℂ)) =
      D • sigma3 + B z * actualSaddleLaxResidual 0 a z * branchGauge (z + 2 * (a : ℂ)) := by
    exact sub_left_inj.mp (hG.deriv ▸ hCoeff)
  have hM : HasDerivAt M ((D • sigma3 + R) * M z) z := by
    apply (mat2_hasDerivAt_mul hB hF).congr_deriv
    have hId : branchGauge (z + 2 * (a : ℂ)) * B z = 1 := (branchGauge_inverse (slitPlane_ne_zero hz)).2
    change (-P * B z) * F z + B z * (actualLaxA 0 z (-6 * (a : ℂ) ^ 2) * F z) = _
    change _ = (D • sigma3 + (B z * actualSaddleLaxResidual 0 a z *
      branchGauge (z + 2 * (a : ℂ)) - P)) * (B z * F z)
    rw [← add_sub_assoc, ← hCoeff', sub_mul, mul_assoc (B z * actualLaxA 0 z _) _ _,
      ← mul_assoc (branchGauge _) _ _, hId, one_mul]
    simp only [← mul_assoc, neg_mul, sub_eq_add_neg, add_comm]
  have hExp := (Complex.hasDerivAt_exp (-kapaevG a z)).comp z hG.neg
  apply (hExp.smul hM).congr_deriv
  change E • ((D • sigma3 + R) * M z) + (E * -D) • M z =
    (D • (sigma3 - 1) + R) * (E • M z)
  rw [Matrix.mul_smul, ← smul_smul, ← smul_add]
  congr 1
  simp only [smul_sub, add_mul, sub_mul, Matrix.smul_mul, one_mul, neg_smul]
  abel

/-- The original entire upper and lower matrices satisfy the shifted central equation. -/
theorem originalSaddleCentral_matrix_hasDerivAt {a σ t : ℝ} (ha : 0 < a) :
    let N := originalSaddleCentralMatrix a σ
    let γ := originalSaddleCentralPhaseDerivative a σ t
    let W := originalSaddleCentralResidual a σ t
    HasDerivAt N ((γ • (sigma3 - 1) + W) * N t) t := by
  let x := -6 * (a : ℂ) ^ 2
  let Z := saddleCentralPath a σ
  let F := if σ = 1 then actualEntireMatrix 0 x else actualLowerEntireMatrix 0 x
  let velocity := saddleCentralVelocity a σ t
  let δ := saddleSpectralModelEigenvalue a (Z t)
  let W := originalSaddleCentralGaugeResidual a (Z t)
  have hF : HasDerivAt F (actualLaxA 0 (Z t) x * F (Z t)) (Z t) := by
    by_cases hSig : σ = 1
    · simpa only [F, ite_eq_left hSig] using actualEntireMatrix_hasDerivAt 0 x (Z t)
    · simpa only [F, ite_eq_right hSig] using actualLowerEntireMatrix_hasDerivAt 0 x (Z t)
  have h := original_saddle_central_normalized_equation a (saddleCentralPath_shift_mem_slit ha) hF
  apply (h.scomp t (saddleCentralPath_hasDerivAt a σ t)).congr_deriv
  change velocity • ((δ • (sigma3 - 1) + W) * originalSaddleCentralMatrix a σ t) =
    ((velocity * δ) • (sigma3 - 1) + velocity • W) * originalSaddleCentralMatrix a σ t
  rw [← Matrix.smul_mul, smul_add, smul_smul]

end WP.Analysis.PainleveKapaevSaddleActual
