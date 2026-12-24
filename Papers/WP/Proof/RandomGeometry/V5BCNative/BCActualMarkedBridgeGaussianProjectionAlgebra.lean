import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianLaw

/-! The covariance decomposition of the actual Gaussian walk into bridge and endpoint. -/

noncomputable section

set_option autoImplicit false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- The symmetric bilinear form of the actual two-dimensional marked offspring covariance. -/
def actualMarkedBridgeCovarianceBilinear (x y : ℝ × ℝ) : ℝ :=
  actualBCMarkedProjectionVariance (1, 0) * x.1 * y.1 +
    actualBCMarkedCrossCovariance * (x.1 * y.2 + x.2 * y.1) +
    actualBCMarkedProjectionVariance (0, 1) * x.2 * y.2

private theorem covarianceBilinear_sum_smul {r : ℕ} (w : Fin r → ℝ) (x : Fin r → ℝ × ℝ)
    (y : ℝ × ℝ) :
    actualMarkedBridgeCovarianceBilinear (∑ i, w i • x i) y =
      ∑ i, w i * actualMarkedBridgeCovarianceBilinear (x i) y := by
  have hF (i : Fin r) : (w i • x i).1 = w i * (x i).1 := rfl
  have hS (i : Fin r) : (w i • x i).2 = w i * (x i).2 := rfl
  unfold actualMarkedBridgeCovarianceBilinear
  simp only [Prod.fst_sum, Prod.snd_sum, hF, hS, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem variance_add_smul (x y : ℝ × ℝ) (w : ℝ) :
    actualBCMarkedProjectionVariance (x + w • y) =
      actualBCMarkedProjectionVariance x +
        2 * w * actualMarkedBridgeCovarianceBilinear x y +
        w ^ 2 * actualBCMarkedProjectionVariance y := by
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  change actualBCMarkedProjectionVariance (x₁ + w * y₁, x₂ + w * y₂) = _
  rw [actualBCMarkedProjectionVariance_quadratic (x₁ + w * y₁) (x₂ + w * y₂),
    actualBCMarkedProjectionVariance_quadratic x₁ x₂,
    actualBCMarkedProjectionVariance_quadratic y₁ y₂]
  unfold actualMarkedBridgeCovarianceBilinear
  ring

private theorem variance_smul (y : ℝ × ℝ) (w : ℝ) :
    actualBCMarkedProjectionVariance (w • y) = w ^ 2 * actualBCMarkedProjectionVariance y := by
  rcases y with ⟨y₁, y₂⟩
  change actualBCMarkedProjectionVariance (w * y₁, w * y₂) = _
  rw [actualBCMarkedProjectionVariance_quadratic (w * y₁) (w * y₂),
    actualBCMarkedProjectionVariance_quadratic y₁ y₂]
  ring

private theorem variance_add_sum (v x : ℝ × ℝ) :
    actualBCMarkedProjectionVariance (v + x) =
      actualBCMarkedProjectionVariance v + 2 * actualMarkedBridgeCovarianceBilinear v x +
        actualBCMarkedProjectionVariance x := by
  simpa using variance_add_smul v x 1

private theorem quadratic_bridge_identity (u v : ℝ × ℝ) :
    2 * actualMarkedBridgeCovarianceBilinear v (u - v) +
      actualBCMarkedProjectionVariance (u - v) =
        actualBCMarkedProjectionVariance u - actualBCMarkedProjectionVariance v := by
  have h := variance_add_sum v (u - v)
  rw [show v + (u - v) = u by abel] at h
  linarith

/-- The Gaussian endpoint and orthogonal bridge fluctuations have exactly split covariance
for the original marked covariance and any squared-normalized physical block lengths. -/
theorem actualMarkedBridgeGaussian_projection_quadratic {r : ℕ}
    (w : Fin r → ℝ) (s : ℝ) (hW : (∑ j, (w j) ^ 2) + s ^ 2 = 1)
    (x : Fin r → ℝ × ℝ) (u : ℝ × ℝ) :
    let v := ∑ j, w j • x j
    (∑ j, actualBCMarkedProjectionVariance (x j + w j • (u - v))) +
      actualBCMarkedProjectionVariance (s • (u - v)) =
        (∑ j, actualBCMarkedProjectionVariance (x j)) -
          actualBCMarkedProjectionVariance v + actualBCMarkedProjectionVariance u := by
  dsimp only
  let v := ∑ j, w j • x j
  let d := u - v
  let Q := actualBCMarkedProjectionVariance
  let C := actualMarkedBridgeCovarianceBilinear
  change (∑ j, Q (x j + w j • d)) + Q (s • d) = (∑ j, Q (x j)) - Q v + Q u
  simp only [Q, variance_add_smul, variance_smul, Finset.sum_add_distrib]
  change (∑ j, Q (x j)) + (∑ j, 2 * w j * C (x j) d) +
      (∑ j, w j ^ 2 * Q d) + s ^ 2 * Q d = _
  have hB : (∑ j, 2 * w j * C (x j) d) = 2 * C v d := by
    change _ = 2 * actualMarkedBridgeCovarianceBilinear (∑ j, w j • x j) d
    rw [covarianceBilinear_sum_smul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hB, ← Finset.sum_mul, add_assoc ((∑ j, Q (x j)) + 2 * C v d), ← add_mul, hW, one_mul]
  have hSplit := quadratic_bridge_identity u v
  change 2 * C v d + Q d = Q u - Q v at hSplit
  linarith

end WP.V5.Brownian.BC.OrdinaryOffspring
