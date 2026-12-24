import Math.Analysis.WeakElliptic.SobolevGain
import Mathlib.Analysis.Normed.Group.Bounded

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal LineDeriv SchwartzMap

namespace WP.Analysis.WeakElliptic
open TemperedDistribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem smooth_direction {g : E → ℂ} (hg : ContDiff ℝ ∞ g) (m : E) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ g x m) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

/-- Distributional product rule for multiplication by a smooth compact cutoff. -/
theorem distribution_lineDeriv_mul_cutoff (u : 𝓢'(E, ℂ)) (g : E → ℂ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (m : E) :
    ∂_{m} (smulLeftCLM ℂ g u) =
      smulLeftCLM ℂ g (∂_{m} u) + smulLeftCLM ℂ (fun x => fderiv ℝ g x m) u := by
  let Dg : E → ℂ := fun x => fderiv ℝ g x m
  have hG : g.HasTemperateGrowth := hgc.hasTemperateGrowth hg
  have hD : Dg.HasTemperateGrowth := (hgc.fderiv_apply ℝ m).hasTemperateGrowth
    (smooth_direction hg m)
  change ∂_{m} (smulLeftCLM ℂ g u) =
    smulLeftCLM ℂ g (∂_{m} u) + smulLeftCLM ℂ Dg u
  ext1 φ
  simp only [lineDerivOp_apply_apply, smulLeftCLM_apply_apply, add_apply, ← map_add]
  congr 1
  have hφ : (SchwartzMap.smulLeftCLM ℂ g φ : E → ℂ) = fun x => g x * φ x := by
    funext x
    simp only [SchwartzMap.smulLeftCLM_apply_apply hG, smul_eq_mul]
  ext x
  simp only [SchwartzMap.smulLeftCLM_apply_apply hG, SchwartzMap.smulLeftCLM_apply_apply hD,
    neg_apply, add_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    hφ, smul_eq_mul]
  rw [fderiv_fun_mul (hg.differentiable (by simp)).differentiableAt
    (φ.differentiable x)]
  simp only [add_apply, smul_apply, smul_eq_mul, Dg]
  ring

/-- Multiplication by a smooth compact cutoff preserves each nonnegative
integer Sobolev order on the same distribution. -/
theorem memSobolev_mul_cutoff (n : ℕ) {u : 𝓢'(E, ℂ)} {g : E → ℂ}
    (hu : MemSobolev (n : ℝ) 2 u) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    MemSobolev (n : ℝ) 2 (smulLeftCLM ℂ g u) := by
  induction n generalizing u g with
  | zero =>
    rw [Nat.cast_zero, memSobolev_zero_iff] at hu ⊢
    obtain ⟨f, rfl⟩ := hu
    obtain ⟨B, hB⟩ := hgc.exists_bound_of_continuous hg.continuous
    have hTop : MemLp g ∞ (volume : Measure E) :=
      memLp_top_of_bound hg.continuous.aestronglyMeasurable B (ae_of_all _ hB)
    refine ⟨hTop.toLp g • f, ?_⟩
    exact (Lp.toTemperedDistribution_smul_eq (r := 2) (hgc.hasTemperateGrowth hg) hTop f).symm
  | succ n ih =>
    rw [Nat.cast_succ] at hu ⊢
    apply memSobolev_gain_one
    · exact ih (hu.mono (by linarith : (n : ℝ) ≤ n + 1)) hg hgc
    · intro i
      let m := stdOrthonormalBasis ℝ E i
      have hDu : MemSobolev (n : ℝ) 2 (∂_{m} u) := by
        simpa only [add_sub_cancel_right] using hu.lineDerivOp (m := m)
      rw [distribution_lineDeriv_mul_cutoff u g hg hgc m]
      exact (ih hDu hg hgc).add
        (ih (hu.mono (by linarith : (n : ℝ) ≤ n + 1))
          (smooth_direction hg m) (hgc.fderiv_apply ℝ m))

end WP.Analysis.WeakElliptic
