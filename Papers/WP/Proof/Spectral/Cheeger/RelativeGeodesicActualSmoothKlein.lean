import Papers.WP.Proof.Geometry.KleinHomeomorph
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Smooth coordinates of the actual Klein disk. -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff UpperHalfPlane
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.Spectral.RelativeGeodesic

/-- The actual Klein coordinate formula extended to all Euclidean points. -/
def totalKleinChart (w : ℂ) : ℂ :=
  ⟨2 * w.re / (w.re ^ 2 + w.im ^ 2 + 1),
    (w.re ^ 2 + w.im ^ 2 - 1) / (w.re ^ 2 + w.im ^ 2 + 1)⟩

/-- The actual Klein coordinate formula is smooth on its ambient plane. -/
theorem totalKleinChart_contDiff : ContDiff ℝ ∞ totalKleinChart := by
  let S (z : ℂ) := z.re ^ 2 + z.im ^ 2
  have hS : ContDiff ℝ ∞ S := (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  have hDen : ContDiff ℝ ∞ (fun w => S w + 1) := hS.add contDiff_const
  have hNe (w : ℂ) : S w + 1 ≠ 0 := by dsimp [S]; positivity
  have hr : ContDiff ℝ ∞ (fun w => 2 * w.re / (S w + 1)) :=
    (contDiff_const.mul Complex.reCLM.contDiff).div hDen hNe
  have hi : ContDiff ℝ ∞ (fun w => (S w - 1) / (S w + 1)) :=
    (hS.sub contDiff_const).div hDen hNe
  have h : ContDiff ℝ ∞ (fun w =>
      ((2 * w.re / (S w + 1) : ℝ) : ℂ) + (((S w - 1) / (S w + 1) : ℝ) : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp hr).add ((Complex.ofRealCLM.contDiff.comp hi).mul contDiff_const)
  convert h using 1
  funext w
  exact (Complex.re_add_im (totalKleinChart w)).symm

/-- The inverse of the original Klein coordinate is smooth at each
point of the actual open disk. -/
theorem actual_inverseKlein_contDiffAt (w : ℂ) (hw : ‖w‖ < 1) :
    ContDiffAt ℝ ∞ inverseKlein w := by
  have hPos : 0 < 1 - Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have hNe : 1 - w.im ≠ 0 := (sub_pos.mpr ((Complex.im_le_norm w).trans_lt hw)).ne'
  have hSq : ContDiff ℝ ∞ (fun z : ℂ => Complex.normSq z) := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hSmooth : ContDiffAt ℝ ∞ (fun z : ℂ => 1 - Complex.normSq z) w :=
    (contDiff_const.sub hSq).contDiffAt
  have hSqrt : ContDiffAt ℝ ∞ (fun z : ℂ => Real.sqrt (1 - Complex.normSq z)) w :=
    (Real.contDiffAt_sqrt (n := (⊤ : ℕ∞)) hPos.ne').comp w hSmooth
  have hDen : ContDiffAt ℝ ∞ (fun z : ℂ => 1 - z.im) w :=
    (contDiff_const.sub Complex.imCLM.contDiff).contDiffAt
  have hr : ContDiffAt ℝ ∞ (fun z : ℂ => z.re / (1 - z.im)) w :=
    Complex.reCLM.contDiff.contDiffAt.div hDen hNe
  have hi := hSqrt.div hDen hNe
  have h : ContDiffAt ℝ ∞ (fun z : ℂ =>
      ((z.re / (1 - z.im) : ℝ) : ℂ) +
      ((Real.sqrt (1 - Complex.normSq z) / (1 - z.im) : ℝ) : ℂ) * Complex.I) w :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp w hr).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp w hi).mul contDiffAt_const)
  convert h using 1
  funext z
  exact (Complex.re_add_im (inverseKlein z)).symm

/-- The original lifted regular curve stays regular after the Klein
coordinate change. -/
theorem actual_klein_curve_smooth_regular_at (Q : ℝ → ℍ) (t : ℝ)
    (hQ : ContDiffAt ℝ ∞ (fun s => (Q s : ℂ)) t)
    (hReg : deriv (fun s => (Q s : ℂ)) t ≠ 0) :
    ContDiffAt ℝ ∞ (fun s => klein (Q s)) t ∧ deriv (fun s => klein (Q s)) t ≠ 0 := by
  have hC : ContDiffAt ℝ ∞ (fun s => klein (Q s)) t :=
    totalKleinChart_contDiff.contDiffAt.comp t hQ
  refine ⟨hC,?_⟩
  intro hZero
  have hInv := (actual_inverseKlein_contDiffAt (klein (Q t)) (klein_norm_lt_one (Q t))).differentiableAt (by simp)
  have hD := hInv.hasFDerivAt.comp_hasDerivAt t (hC.differentiableAt (by simp)).hasDerivAt
  change HasDerivAt (fun s => inverseKlein (klein (Q s))) _ t at hD
  simp only [inverseKlein_klein,hZero,map_zero] at hD
  exact hReg hD.deriv

end WP.Spectral.RelativeGeodesic
