import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistVelocity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistPeriodicLog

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

theorem zeroWinding_phase {f : ℝ → ℂ} {B : ℝ → ℝ}
    (hf : ZeroWinding f) (hc : Continuous B)
    {k : ℕ} (hk : 0 < k) (hp : Periodic B (k : ℝ)) :
    ZeroWinding (fun r => unitPhase (f r) (B r)) := by
  obtain ⟨G, l, hg, hl, he, hG⟩ := hf
  refine ⟨fun r => ((G r).im : ℂ) * Complex.I + (B r : ℂ) * Ω, k*l,
    by fun_prop, Nat.mul_pos hk hl, ?_, ?_⟩
  · intro r
    dsimp only
    rw [← he, unitPhase_exp]
  have h₁ : Periodic B ((k*l : ℕ) : ℝ) := by simpa [mul_comm] using hp.nat_mul l
  have h₂ : Periodic G ((k*l : ℕ) : ℝ) := by simpa using hG.nat_mul k
  intro r
  dsimp only
  rw [h₁ r, h₂ r]

theorem multiWaist_angle (S : List I) {k : ℕ} (hk : 0 < k)
    {w : RealModel d → (I → ℝ) → ℂ} {x : RealModel d}
    {z : RealModel d → ℂ} {B : RealModel d → ℝ}
    (hz : ContDiffAt ℝ 1 z x) (hn : z x ≠ 0) (hB : ContDiffAt ℝ 1 B x)
    (hw : ∀ᶠ y in 𝓝 x, ∀ u, ContDiffAt ℝ 1 (uncurry w) (y, u) ∧ w y u ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, w y 0 = unitPhase (z y) (B y))
    (hp : ∀ i ∈ S, ∀ u, w x (waistShift i k u) = w x u)
    (h₀ : ∀ i ∈ S, ZeroWinding (fun r => w x (waistShift i r 0))) :
    ∃ C : V → ℝ, ContDiffAt ℝ 1 C x ∧
      (∀ i ∈ S, ∀ (c : ℝ → V) (τ : V), c 0 = x → HasDerivAt c τ 0 →
        (∀ᶠ r in 𝓝 (0 : ℝ), ∀ u, w (c r) u = w x (waistShift i r u)) →
        corrected z C x ![τ] = 0) ∧
      ∀ (c : ℝ → V) (τ : V), c 0 = x → HasDerivAt c τ 0 →
        (∀ᶠ r in 𝓝 (0 : ℝ), ∀ u, w (c r) u = w x u * wave r) →
        corrected z C x ![τ] = 1 := by
  obtain ⟨H, hc, he', hH⟩ := waist_log hw
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h (y) : Continuous (H y) := hc.comp (continuous_const.prodMk continuous_id)
  have hh : ∀ᶠ y in 𝓝 x, Complex.exp (H y 0) = unitPhase (z y) (B y) ∧ Continuous (H y) :=
    (he'.and he).mono fun y hy => ⟨(hy.1 0).trans hy.2, h y⟩
  refine ⟨waistCorrection S k H B, waistCorrection_regular S hk' hH hB, ?_, ?_⟩
  · intro i hi c τ hz' hd ht
    have hm := waist_log_period (h x) he'.self_of_nhds i (h₀ i hi) hk (hp i hi)
    apply waistCorrection_zero hk' hz hn hB hH hh i hi hm hz' hd
    have hc' : Tendsto c (𝓝 0) (𝓝 x) := hz' ▸ hd.continuousAt.tendsto
    filter_upwards [ht, hc'.eventually he'] with r hr hr' u
    rw [hr', hr, he'.self_of_nhds]
  intro c τ hz' hd ht
  apply waistCorrection_unit S hk' hz hn hB hH hh hz' hd
  have hc' : Tendsto c (𝓝 0) (𝓝 x) := hz' ▸ hd.continuousAt.tendsto
  filter_upwards [ht, hc'.eventually he'] with r hr hr' u
  rw [hr', hr, he'.self_of_nhds]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
