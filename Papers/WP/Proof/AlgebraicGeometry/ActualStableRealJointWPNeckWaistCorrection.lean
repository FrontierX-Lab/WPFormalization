import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleCharacter
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistMeanLog
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistSpeed
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleUnitPhase

/-! Averaging phase corrections over a finite family of commuting short waist flows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open MeasureTheory
variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
variable {x : E}
local notation "A" => I → ℝ
local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)


def waistCorrection (S : List I) (k : ℝ) (H : E → (A) → ℂ) (B : E → ℝ) (y : E) : ℝ :=
  B y + (waistMean k S (H y) 0 - H y 0).im / (2 * Real.pi)

theorem waistCorrection_regular (S : List I) {k : ℝ} (hk : 0 < k)
    {H : E → (A) → ℂ} {B : E → ℝ}
    (hH : ∀ u, ContDiffAt ℝ 1 (uncurry H) (x, u)) (hB : ContDiffAt ℝ 1 B x) :
    ContDiffAt ℝ 1 (waistCorrection S k H B) x := by
  have hc : ContDiffAt ℝ 1 (fun y => (y, (0 : A))) x :=
    contDiffAt_id.prodMk contDiffAt_const
  have h := ((waistMean_regular S hk hH 0).comp (f := fun y => (y, 0)) x hc).sub
    ((hH 0).comp (f := fun y => (y, 0)) x hc)
  exact hB.add ((Complex.imCLM.contDiff.contDiffAt.comp _ h).div_const _)

omit [Fintype I] [LocallyCompactSpace E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem waistCorrection_phase (S : List I) (k : ℝ)
    {H : E → (A) → ℂ} {B : E → ℝ} {z : E → ℂ}
    (hn : z x ≠ 0) (he : Complex.exp (H x 0) = unitPhase (z x) (B x)) :
    unitPhase (z x) (waistCorrection S k H B x) =
      unitPhase (Complex.exp (waistMean k S (H x) 0)) 0 := by
  let G := waistMean k S (H x) 0
  let r := (G - H x 0).im / (2 * Real.pi)
  have h : r = 0 + 0 - (H x 0 - G).im / (2 * Real.pi) := by
    simp only [r, Complex.sub_im]
    ring
  have he' := unitPhase_shift (u := G) rfl he h
  rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at he'
  rw [← he']
  change unitPhase (z x) (B x + r) = _
  conv_rhs => rw [unitPhase, norm_unitPhase hn, Complex.ofReal_one, div_one]
  rw [unitPhase, unitPhase, Complex.ofReal_add, add_mul, Complex.exp_add]
  exact (mul_assoc _ _ _).symm

theorem waistCorrection_wave (w : ℂ) (r : ℝ) :
    unitPhase (w * wave r) 0 = unitPhase w 0 * wave r := by
  simp only [unitPhase, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    norm_mul, wave_norm]
  exact mul_div_right_comm _ _ _

theorem waistCorrection_smooth (S : List I) {k : ℝ} (hk : 0 < k)
    {H : E → (A) → ℂ} {B : E → ℝ} {z : E → ℂ}
    (hz : ContDiffAt ℝ 1 z x) (hn : z x ≠ 0)
    (hH : ∀ u, ContDiffAt ℝ 1 (uncurry H) (x, u)) (hB : ContDiffAt ℝ 1 B x) :
    ContDiffAt ℝ 1 (fun y => unitPhase (z y) (waistCorrection S k H B y)) x := by
  have hc : ContDiffAt ℝ 1 (fun y => (‖z y‖ : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (hz.norm ℝ hn)
  have h := (Complex.ofRealCLM.contDiff.contDiffAt.comp x (waistCorrection_regular S hk hH hB))
  simp only [unitPhase, div_eq_mul_inv]
  exact (hz.mul (hc.inv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn)))).mul
    (h.mul contDiffAt_const).cexp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
