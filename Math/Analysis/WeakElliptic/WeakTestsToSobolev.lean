import Math.Analysis.WeakElliptic.LocalizedSobolevEquation
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal Laplacian SchwartzMap

namespace WP.Analysis.WeakElliptic

open TemperedDistribution

/-- The ordinary weak Laplacian test formula implies the exact cutoff
equation in the existing space of tempered distributions. -/
theorem forced_cutoff_equation_of_weak_tests
    {U : Set ℂ} {V F : ℂ → ℂ} (f : Lp ℂ 2 (volume : Measure ℂ)) (hU : IsOpen U)
    (hV : ContDiffOn ℝ ∞ V U) (hF : ContDiffOn ℝ ∞ F U)
    (hEq : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, Laplacian.laplacian φ z * f z) =
        (∫ z, φ z * V z * f z) + ∫ z, φ z * F z)
    (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ U) :
    smulLeftCLM ℂ g (Δ (f : 𝓢'(ℂ, ℂ))) = smulLeftCLM ℂ (g * V) (f : 𝓢'(ℂ, ℂ)) +
      compactSourceDistribution (g * F) := by
  have hT := hgc.hasTemperateGrowth hg
  have hP : ContDiff ℝ ∞ (g * V) := cutoff_potential_smooth hU hV hg hgU
  have hTP := (hgc.mul_right : HasCompactSupport (g * V)).hasTemperateGrowth hP
  ext1 ψ
  simp only [TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.laplacian_apply_apply,
    Lp.toTemperedDistribution_apply, SchwartzMap.laplacian_apply, smul_eq_mul]
  let φ : ℂ → ℂ := fun x => g x * ψ x
  have hφ : ContDiff ℝ ∞ φ := hg.mul ψ.smooth'
  have hφc : HasCompactSupport φ := hgc.mul_right
  have hφU : tsupport φ ⊆ U := by
    apply (closure_mono ?_).trans hgU
    intro z hz
    exact fun hgz => hz (by simp [φ, hgz])
  have hfun : (SchwartzMap.smulLeftCLM ℂ g ψ : ℂ → ℂ) = φ := by
    funext z
    simp only [φ, SchwartzMap.smulLeftCLM_apply_apply hT, smul_eq_mul]
  rw [hfun, hEq φ hφ hφc hφU]
  change _ = (smulLeftCLM ℂ (g * V) (f : 𝓢'(ℂ, ℂ))) ψ +
    (compactSourceDistribution (g * F)) ψ
  rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
  apply congrArg₂ (· + ·)
  · apply integral_congr_ae
    filter_upwards with z
    simp only [SchwartzMap.smulLeftCLM_apply_apply hTP, Pi.mul_apply, smul_eq_mul, φ]
    ring
  · have hFC : HasCompactSupport (g * F) := hgc.mul_right
    have hFT := hFC.hasTemperateGrowth (cutoff_potential_smooth hU hF hg hgU)
    change _ = (volume : Measure ℂ).toTemperedDistribution (SchwartzMap.smulLeftCLM ℂ (g * F) ψ)
    rw [Measure.toTemperedDistribution_apply (μ := (volume : Measure ℂ))]
    apply integral_congr_ae
    filter_upwards with z
    simp only [SchwartzMap.smulLeftCLM_apply_apply hFT, Pi.mul_apply, smul_eq_mul, φ]
    ring

/-- The exact compact-test equation with square-integrable forcing yields
its localized equality in the existing tempered distribution space. -/
theorem L2_cutoff_equation_of_weak_tests
    {U : Set ℂ} (f F : Lp ℂ 2 (volume : Measure ℂ))
    (hEq : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, Laplacian.laplacian φ z * f z) = ∫ z, φ z * F z)
    (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ U) :
    smulLeftCLM ℂ g (Δ (f : 𝓢'(ℂ, ℂ))) = smulLeftCLM ℂ g (F : 𝓢'(ℂ, ℂ)) := by
  have hT := hgc.hasTemperateGrowth hg
  ext1 ψ
  simp only [TemperedDistribution.smulLeftCLM_apply_apply,TemperedDistribution.laplacian_apply_apply,
    Lp.toTemperedDistribution_apply,SchwartzMap.laplacian_apply,smul_eq_mul]
  let φ : ℂ → ℂ := fun x => g x * ψ x
  have hφ : ContDiff ℝ ∞ φ := hg.mul ψ.smooth'
  have hφc : HasCompactSupport φ := hgc.mul_right
  have hφU : tsupport φ ⊆ U := by
    apply (closure_mono ?_).trans hgU
    intro z hz
    exact fun hgz => hz (by simp [φ,hgz])
  have hfun : (SchwartzMap.smulLeftCLM ℂ g ψ : ℂ → ℂ) = φ := by
    funext z
    simp only [φ,SchwartzMap.smulLeftCLM_apply_apply hT,smul_eq_mul]
  rw [hfun,hEq φ hφ hφc hφU]

/-- Local smoothness in the original L² class, starting just from the actual
compact test formula. -/
theorem local_smooth_representative_of_forced_weak_tests
    {U : Set ℂ} {V F : ℂ → ℂ} (f : Lp ℂ 2 (volume : Measure ℂ)) (hU : IsOpen U)
    (hV : ContDiffOn ℝ ∞ V U) (hF : ContDiffOn ℝ ∞ F U)
    (hEq : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, Laplacian.laplacian φ z * f z) =
        (∫ z, φ z * V z * f z) + ∫ z, φ z * F z)
    (x : ℂ) (hx : x ∈ U) :
    ∃ r > 0, Metric.ball x r ⊆ U ∧ ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧
      u =ᵐ[volume.restrict (Metric.ball x r)] (f : ℂ → ℂ) :=
  local_smooth_representative_of_forced_cutoff_equation f hU hV hF
    (forced_cutoff_equation_of_weak_tests f hU hV hF hEq) x hx

/-- The ordinary weak Laplacian test formula implies the exact cutoff
equation in the existing space of tempered distributions. -/
theorem cutoff_equation_of_weak_tests
    {U : Set ℂ} {V : ℂ → ℂ} (f : Lp ℂ 2 (volume : Measure ℂ)) (hU : IsOpen U)
    (hV : ContDiffOn ℝ ∞ V U)
    (hEq : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, Laplacian.laplacian φ z * f z) = ∫ z, φ z * V z * f z)
    (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ U) :
    smulLeftCLM ℂ g (Δ (f : 𝓢'(ℂ, ℂ))) = smulLeftCLM ℂ (g * V) (f : 𝓢'(ℂ, ℂ)) := by
  exact by
    simpa using forced_cutoff_equation_of_weak_tests f hU hV (F := 0) contDiffOn_const
      (fun φ hφ hφc hφU => by simpa using hEq φ hφ hφc hφU) g hg hgc hgU

/-- Local smoothness in the original L² class, starting just from the actual
compact test formula. -/
theorem local_smooth_representative_of_weak_tests
    {U : Set ℂ} {V : ℂ → ℂ} (f : Lp ℂ 2 (volume : Measure ℂ)) (hU : IsOpen U)
    (hV : ContDiffOn ℝ ∞ V U)
    (hEq : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, Laplacian.laplacian φ z * f z) = ∫ z, φ z * V z * f z)
    (x : ℂ) (hx : x ∈ U) :
    ∃ r > 0, Metric.ball x r ⊆ U ∧ ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧
      u =ᵐ[volume.restrict (Metric.ball x r)] (f : ℂ → ℂ) :=
  local_smooth_representative_of_cutoff_equation f hU hV
    (cutoff_equation_of_weak_tests f hU hV hEq) x hx

end WP.Analysis.WeakElliptic
