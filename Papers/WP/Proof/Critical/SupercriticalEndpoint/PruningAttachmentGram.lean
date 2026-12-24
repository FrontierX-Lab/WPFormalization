import Mathlib.Analysis.CStarAlgebra.Matrix

/-! The operator norm of the simultaneous weighted attachment Gram matrix. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace WP.V5.Stage1.PruningAttachment

open InnerProductSpace

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The Euclidean matrix of the simultaneous centered evaluations, with
the retained conductance factors on both sides. The coefficient of a
high edge in the evaluation is its signed descendant coefficient. -/
def scaledAttachmentGram (κ : I → ℝ) (κHigh : J → ℝ) (β : I → J → ℝ) : Matrix I I ℝ :=
  fun i j => Real.sqrt (κ i) * (∑ e, β i e * β j e / κHigh e) * Real.sqrt (κ j)

theorem scaledAttachmentGram_trace (κ : I → ℝ) (κHigh : J → ℝ) (β : I → J → ℝ)
    (hκ : ∀ i, 0 ≤ κ i) :
    Matrix.trace (scaledAttachmentGram κ κHigh β) =
      ∑ i, κ i * ∑ e, β i e ^ 2 / κHigh e := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  change Real.sqrt (κ i) * (∑ e, β i e * β i e / κHigh e) * Real.sqrt (κ i) = _
  simp only [← pow_two]
  rw [show ∀ a : ℝ, Real.sqrt (κ i) * a * Real.sqrt (κ i) =
      Real.sqrt (κ i) ^ 2 * a by intro a; ring, Real.sq_sqrt (hκ i)]

/-- The exact scaled Gram operator is a sum of rank-one operators. Its
operator norm is controlled by its trace on the whole Euclidean space. -/
theorem scaledAttachmentGram_opNorm_le_trace [DecidableEq I]
    (κ : I → ℝ) (κHigh : J → ℝ) (β : I → J → ℝ)
    (hκ : ∀ i, 0 ≤ κ i) (hHigh : ∀ e, 0 < κHigh e) :
    ‖(Matrix.toEuclideanLin (scaledAttachmentGram κ κHigh β)).toContinuousLinearMap‖ ≤
      Matrix.trace (scaledAttachmentGram κ κHigh β) := by
  let z (e : J) : EuclideanSpace ℝ I :=
    WithLp.toLp 2 (fun i => Real.sqrt (κ i) * β i e / Real.sqrt (κHigh e))
  have hMat : scaledAttachmentGram κ κHigh β = ∑ e, Matrix.vecMulVec (z e) (z e) := by
    ext i j
    unfold scaledAttachmentGram
    rw [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    rw [Matrix.vecMulVec_apply]
    change Real.sqrt (κ i) * (β i e * β j e / κHigh e) * Real.sqrt (κ j) =
      (Real.sqrt (κ i) * β i e / Real.sqrt (κHigh e)) *
        (Real.sqrt (κ j) * β j e / Real.sqrt (κHigh e))
    conv_lhs => rw [← Real.sq_sqrt (hHigh e).le]
    ring
  have hRank (e : J) :
      (Matrix.toEuclideanLin (Matrix.vecMulVec (z e) (z e))).toContinuousLinearMap =
        rankOne ℝ (z e) (z e) := by
    have hLin : Matrix.toEuclideanLin (Matrix.vecMulVec (z e) (z e)) =
        (rankOne ℝ (z e) (z e) : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I) := by
      apply Matrix.toEuclideanLin.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      simpa only [star_trivial] using
        (InnerProductSpace.symm_toEuclideanLin_rankOne (z e) (z e)).symm
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg (fun f : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I => f x)
      hLin
  have hNorm (e : J) : ‖z e‖ ^ 2 = ∑ i, κ i * (β i e ^ 2 / κHigh e) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    change (Real.sqrt (κ i) * β i e / Real.sqrt (κHigh e)) ^ 2 = _
    rw [div_pow, mul_pow, Real.sq_sqrt (hκ i), Real.sq_sqrt (hHigh e).le]
    ring
  rw [scaledAttachmentGram_trace κ κHigh β hκ, hMat, map_sum, map_sum]
  simp_rw [hRank]
  calc
    _ ≤ ∑ e, ‖rankOne ℝ (z e) (z e)‖ := norm_sum_le _ _
    _ = ∑ e, ∑ i, κ i * (β i e ^ 2 / κHigh e) := by simp_rw [norm_rankOne, ← pow_two, hNorm]
    _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]

/-- The same Gram operator bounds the squared norm of all attachments at once.
This retains their correlations and applies also when either index type is empty. -/
theorem scaledAttachment_sum_sq_le_opNorm [DecidableEq I]
    (κ : I → ℝ) (κHigh : J → ℝ) (β : I → J → ℝ) (j : J → ℝ)
    (hκ : ∀ i, 0 ≤ κ i) (hHigh : ∀ e, 0 < κHigh e) :
    (∑ i, κ i * (∑ e, β i e * j e) ^ 2) ≤
      ‖(Matrix.toEuclideanLin (scaledAttachmentGram κ κHigh β)).toContinuousLinearMap‖ *
        (∑ e, κHigh e * j e ^ 2) := by
  classical
  let B : Matrix I J ℝ := fun i e => Real.sqrt (κ i) * β i e / Real.sqrt (κHigh e)
  let x : EuclideanSpace ℝ J := WithLp.toLp 2 (fun e => Real.sqrt (κHigh e) * j e)
  have hGram : B * Bᴴ = scaledAttachmentGram κ κHigh β := by
    ext i k
    rw [Matrix.mul_apply, scaledAttachmentGram, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    simp only [Matrix.conjTranspose_apply, star_trivial]
    change (Real.sqrt (κ i) * β i e / Real.sqrt (κHigh e)) *
        (Real.sqrt (κ k) * β k e / Real.sqrt (κHigh e)) =
      Real.sqrt (κ i) * (β i e * β k e / κHigh e) * Real.sqrt (κ k)
    conv_rhs => rw [← Real.sq_sqrt (hHigh e).le]
    ring
  have hProduct (i : I) : (B *ᵥ x) i = Real.sqrt (κ i) * ∑ e, β i e * j e := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    change (Real.sqrt (κ i) * β i e / Real.sqrt (κHigh e)) *
        (Real.sqrt (κHigh e) * j e) = _
    field_simp [(Real.sqrt_pos.mpr (hHigh e)).ne']
  let y : EuclideanSpace ℝ I := (EuclideanSpace.equiv I ℝ).symm (B *ᵥ x)
  have hNormY : ‖y‖ ^ 2 = ∑ i, κ i * (∑ e, β i e * j e) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    change (B *ᵥ x) i ^ 2 = _
    rw [hProduct, mul_pow, Real.sq_sqrt (hκ i)]
  have hNormX : ‖x‖ ^ 2 = ∑ e, κHigh e * j e ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro e _
    change (Real.sqrt (κHigh e) * j e) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (hHigh e).le]
  have hNormB : ‖scaledAttachmentGram κ κHigh β‖ = ‖B‖ ^ 2 := by
    rw [← hGram, show B * Bᴴ = (Bᴴ)ᴴ * Bᴴ by simp,
      Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.l2_opNorm_conjTranspose, pow_two]
  rw [← hNormY, ← hNormX]
  change ‖y‖ ^ 2 ≤ ‖scaledAttachmentGram κ κHigh β‖ * ‖x‖ ^ 2
  rw [hNormB, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec B x) 2

end WP.V5.Stage1.PruningAttachment
