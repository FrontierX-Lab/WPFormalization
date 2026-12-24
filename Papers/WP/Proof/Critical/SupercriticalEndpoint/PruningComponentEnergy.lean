import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentGram
import Mathlib.Analysis.Complex.Basic

/-! Simultaneous component-mean energy estimate (Q.13). -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace WP.V5.Stage1.PruningAttachment

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

/-- Real coefficients act on both coordinates of a complex low-space
function with the same operator norm. -/
theorem scaledAttachment_sum_norm_sq_le_opNorm
    (κ : I → ℝ) (κHigh : J → ℝ) (β : I → J → ℝ) (j : J → ℂ)
    (hκ : ∀ i, 0 ≤ κ i) (hHigh : ∀ e, 0 < κHigh e) :
    (∑ i, κ i * ‖∑ e, (β i e : ℂ) * j e‖ ^ 2) ≤
      ‖(Matrix.toEuclideanLin (scaledAttachmentGram κ κHigh β)).toContinuousLinearMap‖ *
        (∑ e, κHigh e * ‖j e‖ ^ 2) := by
  have hre := scaledAttachment_sum_sq_le_opNorm κ κHigh β (fun e => (j e).re) hκ hHigh
  have him := scaledAttachment_sum_sq_le_opNorm κ κHigh β (fun e => (j e).im) hκ hHigh
  simpa only [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, ← sq, mul_add, Finset.sum_add_distrib]
    using add_le_add hre him

private def weightedEdges (κ : I → ℝ) (f : I → ℂ) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 (fun i => (Real.sqrt (κ i) : ℂ) * f i)

omit [DecidableEq I] in
private theorem weightedEdges_norm_sq (κ : I → ℝ) (f : I → ℂ) (hκ : ∀ i, 0 ≤ κ i) :
    ‖weightedEdges κ f‖ ^ 2 = ∑ i, κ i * ‖f i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  change ‖(Real.sqrt (κ i) : ℂ) * f i‖ ^ 2 = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (hκ i)]

/-- The star energy of the component means, using the exact Gram factor.
The endpoint observations and the high-edge jumps are used jointly. -/
theorem component_mean_energy_le
    (κ : I → ℝ) (κHigh : J → ℝ) (β : I → J → ℝ) (j : J → ℂ)
    (p q a₀ a₁ y₀ y₁ : I → ℂ)
    (A T E : ℝ) (hA : 0 ≤ A) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hκ : ∀ i, 0 ≤ κ i) (hHigh : ∀ e, 0 < κHigh e)
    (hcollar : (∑ i, κ i * ‖p i - q i‖ ^ 2) ≤ E)
    (htrace : (∑ i, κ i * (‖p i - a₀ i‖ ^ 2 + ‖q i - a₁ i‖ ^ 2)) ≤ T * E)
    (hhighEnergy : (∑ e, κHigh e * ‖j e‖ ^ 2) ≤ A * E)
    (hcenter : ∀ i, (y₀ i - a₀ i) - (y₁ i - a₁ i) = ∑ e, (β i e : ℂ) * j e) :
    let L := ‖(Matrix.toEuclideanLin (scaledAttachmentGram κ κHigh β)).toContinuousLinearMap‖
    (∑ i, κ i * ‖y₀ i - y₁ i‖ ^ 2) ≤
      (1 + Real.sqrt (2 * T) + Real.sqrt (A * L)) ^ 2 * E := by
  dsimp only
  let L := ‖(Matrix.toEuclideanLin (scaledAttachmentGram κ κHigh β)).toContinuousLinearMap‖
  let u := weightedEdges κ (fun i => p i - q i)
  let v := weightedEdges κ (fun i => (a₀ i - p i) + (q i - a₁ i))
  let w := weightedEdges κ (fun i => (y₀ i - a₀ i) - (y₁ i - a₁ i))
  have hsplit : weightedEdges κ (fun i => y₀ i - y₁ i) = (u + v) + w := by
    ext i
    change (Real.sqrt (κ i) : ℂ) * (y₀ i - y₁ i) =
      (Real.sqrt (κ i) : ℂ) * (p i - q i) +
        (Real.sqrt (κ i) : ℂ) * ((a₀ i - p i) + (q i - a₁ i)) +
        (Real.sqrt (κ i) : ℂ) * ((y₀ i - a₀ i) - (y₁ i - a₁ i))
    ring
  have hu : ‖u‖ ≤ Real.sqrt E := by
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hE,
      weightedEdges_norm_sq _ _ hκ]
    exact hcollar
  have hv : ‖v‖ ≤ Real.sqrt (2 * T) * Real.sqrt E := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ Real.sqrt (2 * T) * Real.sqrt E),
      mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * T), Real.sq_sqrt hE,
      weightedEdges_norm_sq _ _ hκ]
    calc
      _ ≤ ∑ i, 2 * (κ i * (‖p i - a₀ i‖ ^ 2 + ‖q i - a₁ i‖ ^ 2)) := by
        apply Finset.sum_le_sum
        intro i _
        have hs := pow_le_pow_left₀ (norm_nonneg _)
          (norm_add_le (a₀ i - p i) (q i - a₁ i)) 2
        rw [norm_sub_rev (a₀ i) (p i)] at hs
        have htwo : ‖(a₀ i - p i) + (q i - a₁ i)‖ ^ 2 ≤
            2 * (‖p i - a₀ i‖ ^ 2 + ‖q i - a₁ i‖ ^ 2) := by
          nlinarith [sq_nonneg (‖p i - a₀ i‖ - ‖q i - a₁ i‖)]
        exact (mul_le_mul_of_nonneg_left htwo (hκ i)).trans_eq (by ring)
      _ = 2 * (∑ i, κ i * (‖p i - a₀ i‖ ^ 2 + ‖q i - a₁ i‖ ^ 2)) :=
        (Finset.mul_sum ..).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_left htrace (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
        (by ring)
  have hw : ‖w‖ ≤ Real.sqrt (A * L) * Real.sqrt E := by
    have hL : 0 ≤ L := norm_nonneg _
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ Real.sqrt (A * L) * Real.sqrt E),
      mul_pow, Real.sq_sqrt (mul_nonneg hA hL), Real.sq_sqrt hE,
      weightedEdges_norm_sq _ _ hκ]
    simp_rw [hcenter]
    exact (scaledAttachment_sum_norm_sq_le_opNorm κ κHigh β j hκ hHigh).trans
      ((mul_le_mul_of_nonneg_left hhighEnergy hL).trans_eq (by ring))
  have hnorm : ‖(u + v) + w‖ ≤
      (1 + Real.sqrt (2 * T) + Real.sqrt (A * L)) * Real.sqrt E := by
    calc
      _ ≤ ‖u + v‖ + ‖w‖ := norm_add_le _ _
      _ ≤ (‖u‖ + ‖v‖) + ‖w‖ := add_le_add (norm_add_le u v) le_rfl
      _ ≤ _ := (add_le_add (add_le_add hu hv) hw).trans_eq (by ring)
  rw [← weightedEdges_norm_sq _ _ hκ, hsplit, ← Real.sq_sqrt hE, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

end WP.V5.Stage1.PruningAttachment
