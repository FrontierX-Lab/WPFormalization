import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistInvariant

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


theorem waistMean_dist (S : List I) {k : ℝ} (hk : 0 < k) {f : (A) → ℂ}
    (hf : ∀ u, ContDiffAt ℝ 1 f u) {z : ℂ} {δ : ℝ}
    (hd : ∀ u, ‖f u - z‖ ≤ δ) (u : A) : ‖waistMean k S f u - z‖ ≤ δ := by
  induction S generalizing u with
  | nil => exact hd u
  | cons i S ih =>
    let F := fun r => waistMean k S f (waistShift i r u)
    have hc : Continuous F := (waistMean_smooth S hk hf).continuous.comp
        ((waistShift_regular i).continuous.comp (continuous_const.prodMk continuous_id))
    have he : waistMean k (i :: S) f u - z =
        (∫ r in (0 : ℝ)..k, F r - z) / (k : ℂ) := by
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, Complex.real_smul, sub_div,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hk.ne')]
      rfl
    rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, div_le_iff₀ hk]
    simpa only [sub_zero, abs_of_pos hk] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := k)
        (f := fun t => F t - z) (fun r _ => ih (waistShift i r u))

def waistWeight (S : List I) (k : ℝ) (w : E → (A) → ℂ) (y : E) : ℝ :=
  (waistMean k S (w y) 0).re

theorem waistWeight_regular (S : List I) {k : ℝ} (hk : 0 < k) {w : E → (A) → ℂ}
    (hw : ∀ u, ContDiffAt ℝ 1 (uncurry w) (x, u)) :
    ContDiffAt ℝ 1 (waistWeight S k w) x := by
  have hc : ContDiffAt ℝ 1 (fun y => (y, (0 : A))) x :=
    contDiffAt_id.prodMk contDiffAt_const
  exact Complex.reCLM.contDiff.contDiffAt.comp _
    ((waistMean_regular S hk hw 0).comp (f := fun y => (y, 0)) x hc)

omit [LocallyCompactSpace E] in
theorem waistWeight_bound (S : List I) {k : ℝ} (hk : 0 < k) {w : E → (A) → ℂ}
    (hw : ∀ u, ContDiffAt ℝ 1 (uncurry w) (x, u))
    (hd : ∀ u, ‖w x u - (1 / 2 : ℂ)‖ ≤ (1 / 2 : ℝ)) :
    waistWeight S k w x ∈ Icc (0 : ℝ) 1 := by
  have hf (u) : ContDiffAt ℝ 1 (w x) u :=
    (hw u).comp (f := fun v => (x, v)) u (contDiffAt_const.prodMk contDiffAt_id)
  have h := (Complex.abs_re_le_norm _).trans (waistMean_dist S hk hf hd 0)
  rw [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re, abs_le] at h
  unfold waistWeight
  constructor <;> linarith

theorem waistWeight_speed (S : List I) {k : ℝ} (hk : 0 < k) {w : E → (A) → ℂ}
    (hw : ∀ u, ContDiffAt ℝ 1 (uncurry w) (x, u))
    {c : ℝ → E} {τ : E} (h₀ : c 0 = x) (hd : HasDerivAt c τ 0)
    (he : ∀ᶠ r in 𝓝 (0 : ℝ), waistWeight S k w (c r) = waistWeight S k w x) :
    fderiv ℝ (waistWeight S k w) x τ = 0 := by
  have h := ((waistWeight_regular S hk hw).differentiableAt one_ne_zero).hasFDerivAt
  have h' : HasFDerivAt (waistWeight S k w) (fderiv ℝ (waistWeight S k w) x) (c 0) := by
    rw [h₀]
    exact h
  exact (h'.comp_hasDerivAt 0 hd).unique
    ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq he)

theorem waistWeight_zero {S : List I} {k : ℝ} (hk : 0 < k) {w : E → (A) → ℂ}
    (hw : ∀ u, ContDiffAt ℝ 1 (uncurry w) (x, u)) (i : I) (hi : i ∈ S)
    (hp : ∀ u, w x (waistShift i k u) = w x u)
    {c : ℝ → E} {τ : E} (h₀ : c 0 = x) (hd : HasDerivAt c τ 0)
    (he : ∀ᶠ r in 𝓝 (0 : ℝ), w (c r) = w x ∘ waistShift i r) :
    fderiv ℝ (waistWeight S k w) x τ = 0 := by
  apply waistWeight_speed S hk hw h₀ hd
  filter_upwards [he] with r hr
  rw [waistWeight, hr, waistMean_shift, waistMean_fixed S k _ i hi hp, waistWeight]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
