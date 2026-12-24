import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistLogOpen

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

theorem multiWaist_open (S : List I) {k : ℕ} (hk : 0 < k)
    {w : RealModel d → (I → ℝ) → ℂ} {x : RealModel d}
    {z : RealModel d → ℂ} {B : RealModel d → ℝ}
    (hz : ContDiffAt ℝ 1 z x) (hn : z x ≠ 0) (hB : ContDiffAt ℝ 1 B x)
    (hw : ∀ᶠ y in 𝓝 x, ∀ u, ContDiffAt ℝ 1 (uncurry w) (y, u) ∧ w y u ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, w y 0 = unitPhase (z y) (B y))
    (hp : ∀ᶠ y in 𝓝 x, ∀ i ∈ S, ∀ u, w y (waistShift i k u) = w y u)
    (h₀ : ∀ i ∈ S, ZeroWinding (fun r => w x (waistShift i r 0))) :
    ∃ C : V → ℝ, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 C y ∧
      (∀ i ∈ S, ∀ (c : ℝ → V) (τ : V), c 0 = y → HasDerivAt c τ 0 →
        (∀ᶠ r in 𝓝 (0 : ℝ), ∀ u, w (c r) u = w y (waistShift i r u)) →
        corrected z C y ![τ] = 0) ∧
      ∀ (c : ℝ → V) (τ : V), c 0 = y → HasDerivAt c τ 0 →
        (∀ᶠ r in 𝓝 (0 : ℝ), ∀ u, w (c r) u = w y u * wave r) →
        corrected z C y ![τ] = 1 := by
  obtain ⟨H, hc, he', _⟩ := waist_log hw
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h (y) : Continuous (H y) := hc.comp (continuous_const.prodMk continuous_id)
  have hh : ∀ᶠ y in 𝓝 x, Complex.exp (H y 0) = unitPhase (z y) (B y) ∧ Continuous (H y) :=
    (he'.and he).mono fun y hy => ⟨(hy.1 0).trans hy.2, h y⟩
  refine ⟨waistCorrection S k H B, ?_⟩
  have h₁ := log_period_near S hc he' hk hp h₀
  have h₂ := log_regular_near hc he' (hw.mono fun _ hy u => (hy u).1)
  filter_upwards [h₁, h₂, hz.eventually (by simp), hz.continuousAt.eventually_ne hn,
    hB.eventually (by simp), eventually_eventually_nhds.mpr hh,
    eventually_eventually_nhds.mpr he'] with y hp' hr hz₁ hn₁ hB₁ hh₁ he₁
  refine ⟨waistCorrection_regular S hk' hr hB₁, ?_, ?_⟩
  · intro i hi c τ hz' hd ht
    apply waistCorrection_zero hk' hz₁ hn₁ hB₁ hr hh₁ i hi (hp' i hi) hz' hd
    have hc' : Tendsto c (𝓝 0) (𝓝 y) := hz' ▸ hd.continuousAt.tendsto
    filter_upwards [ht, hc'.eventually he₁] with r htr hr' u
    rw [hr', htr, he₁.self_of_nhds]
  intro c τ hz' hd ht
  apply waistCorrection_unit S hk' hz₁ hn₁ hB₁ hr hh₁ hz' hd
  have hc' : Tendsto c (𝓝 0) (𝓝 y) := hz' ▸ hd.continuousAt.tendsto
  filter_upwards [ht, hc'.eventually he₁] with r htr hr' u
  rw [hr', htr, he₁.self_of_nhds]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
