import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section

open FourierTransform MeasureTheory
open scoped ENNReal Laplacian LineDeriv Real SchwartzMap

namespace WP.Analysis.WeakElliptic
open TemperedDistribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- At order two the existing Bessel multiplier is the shifted Euclidean
Laplacian, with the normalization of Mathlib's Fourier transform. -/
theorem bessel_two_eq_shifted_laplacian (u : 𝓢'(E, ℂ)) :
    besselPotential E ℂ 2 u = u + (-(2 * (Real.pi : ℝ)) ^ 2)⁻¹ • Δ u := by
  let g : E → ℂ := fun x => (‖x‖ ^ 2 : ℝ)
  have hg : g.HasTemperateGrowth := by
    dsimp only [g]
    fun_prop
  have h1 : (fun _ : E => (1 : ℂ)).HasTemperateGrowth := by fun_prop
  have he :
      (fun x : E => (((1 + ‖x‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) : ℂ)) =
        (fun _ => (1 : ℂ)) + g := by
    funext x
    norm_num [g]
  have hSum : fourierMultiplierCLM ℂ ((fun _ : E => (1 : ℂ)) + g) u =
      u + fourierMultiplierCLM ℂ g u := by
    rw [fourierMultiplierCLM_apply, smulLeftCLM_add h1 hg, add_apply,
      FourierTransform.fourierInv_add, smulLeftCLM_const, one_smul,
      FourierTransform.fourierInv_fourier_eq, ← fourierMultiplierCLM_apply]
  have hC : (-(2 * (Real.pi : ℝ)) ^ 2) ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  rw [besselPotential, he, hSum, laplacian_eq_fourierMultiplierCLM, smul_smul,
    inv_mul_cancel₀ hC, one_smul]

/-- Two Sobolev derivatives are gained from the actual weak Laplacian. -/
theorem memSobolev_gain_two {u : 𝓢'(E, ℂ)} {s : ℝ}
    (hu : MemSobolev s 2 u) (hΔ : MemSobolev s 2 (Δ u)) :
    MemSobolev (s + 2) 2 u := by
  rw [add_comm, ← memSobolev_besselPotential_iff, bessel_two_eq_shifted_laplacian]
  exact hu.add (hΔ.smul _)

theorem memSobolev_finset_sum {ι : Type*} (S : Finset ι)
    (u : ι → 𝓢'(E, ℂ)) (s : ℝ)
    (h : ∀ i ∈ S, MemSobolev s 2 (u i)) :
    MemSobolev s 2 (∑ i ∈ S, u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- If all Euclidean coordinate derivatives and the distribution itself
have order (s) regularity, the distribution has order (s+1). -/
theorem memSobolev_gain_one {u : 𝓢'(E, ℂ)} {s : ℝ}
    (hu : MemSobolev s 2 u)
    (hD : ∀ i, MemSobolev s 2 (∂_{stdOrthonormalBasis ℝ E i} u)) :
    MemSobolev (s + 1) 2 u := by
  let b := stdOrthonormalBasis ℝ E
  have hΔ : MemSobolev (s - 1) 2 (Δ u) := by
    rw [laplacian_eq_sum b]
    exact memSobolev_finset_sum Finset.univ (fun i => ∂_{b i} (∂_{b i} u)) (s - 1)
      (fun i _ => (hD i).lineDerivOp)
  have h := memSobolev_gain_two (hu.mono (by linarith : s - 1 ≤ s)) hΔ
  convert h using 1
  ring

end WP.Analysis.WeakElliptic
