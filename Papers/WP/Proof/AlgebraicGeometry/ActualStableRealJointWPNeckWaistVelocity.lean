import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistCorrection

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


open ComplexEtale Physical Physical.Weak WP.Geometry.Cohomology
variable {d : ℕ}
local notation "V" => RealModel d
variable {S : List I} {k : ℝ} {H : RealModel d → (I → ℝ) → ℂ}
variable {z : RealModel d → ℂ} {B : RealModel d → ℝ} {x : RealModel d}

theorem waistCorrection_zero (hk : 0 < k)
    (hz : ContDiffAt ℝ 1 z x) (hn : z x ≠ 0) (hB : ContDiffAt ℝ 1 B x)
    (hH : ∀ u, ContDiffAt ℝ 1 (uncurry H) (x, u))
    (he : ∀ᶠ y in 𝓝 x, Complex.exp (H y 0) = unitPhase (z y) (B y) ∧ Continuous (H y))
    (i : I) (hi : i ∈ S) (hp : ∀ u, H x (waistShift i k u) = H x u)
    {c : ℝ → V} {τ : V} (h₀ : c 0 = x) (hd : HasDerivAt c τ 0)
    (ht : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u, Complex.exp (H (c t) u) = Complex.exp (H x (waistShift i t u))) :
    corrected z (waistCorrection S k H B) x ![τ] = 0 := by
  have hf (u) : ContDiffAt ℝ 1 (H x) u :=
    (hH u).comp (f := fun v => (x, v)) u (contDiffAt_const.prodMk contDiffAt_id)
  apply phase_stationary hz hn (waistCorrection_regular S hk hH hB) h₀ hd
  have hc : Tendsto c (𝓝 0) (𝓝 x) := h₀ ▸ hd.continuousAt.tendsto
  filter_upwards [ht, hc.eventually he, hc.eventually (hz.continuousAt.eventually_ne hn)]
    with t ht' he' hn'
  rw [waistCorrection_phase S k hn' he'.1, waistCorrection_phase S k hn he.self_of_nhds.1,
    waistMean_exp_fixed S hk hf he'.2 i hi hp t ht']

theorem waistCorrection_unit (S : List I) (hk : 0 < k)
    (hz : ContDiffAt ℝ 1 z x) (hn : z x ≠ 0) (hB : ContDiffAt ℝ 1 B x)
    (hH : ∀ u, ContDiffAt ℝ 1 (uncurry H) (x, u))
    (he : ∀ᶠ y in 𝓝 x, Complex.exp (H y 0) = unitPhase (z y) (B y) ∧ Continuous (H y))
    {c : ℝ → V} {τ : V} (h₀ : c 0 = x) (hd : HasDerivAt c τ 0)
    (ht : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u, Complex.exp (H (c t) u) = Complex.exp (H x u) * wave t) :
    corrected z (waistCorrection S k H B) x ![τ] = 1 := by
  have hf (u) : ContDiffAt ℝ 1 (H x) u :=
    (hH u).comp (f := fun v => (x, v)) u (contDiffAt_const.prodMk contDiffAt_id)
  apply phase_speed hz hn (waistCorrection_regular S hk hH hB).continuousAt
    (waistCorrection_smooth S hk hz hn hH hB) h₀ hd
  have hc : Tendsto c (𝓝 0) (𝓝 x) := h₀ ▸ hd.continuousAt.tendsto
  filter_upwards [ht, hc.eventually he, hc.eventually (hz.continuousAt.eventually_ne hn)]
    with t ht' he' hn'
  rw [waistCorrection_phase S k hn' he'.1, waistCorrection_phase S k hn he.self_of_nhds.1,
    waistMean_exp S hk hf he'.2
      (ht' : ∀ u, Complex.exp (H (c t) u) = Complex.exp (H x u) * wave t),
    waistCorrection_wave]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
