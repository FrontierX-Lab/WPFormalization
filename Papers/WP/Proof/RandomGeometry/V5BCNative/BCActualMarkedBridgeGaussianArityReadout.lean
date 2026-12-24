import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianArityProduct
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeProportionalParameters
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityFiniteDimensional

/-! The actual Gaussian bridge's cumulative arity is the scalar bridge readout of the increments. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Endpoint := EuclideanSpace ℝ (Fin 2)
private abbrev Blocks (r : ℕ) := PiLp 2 (fun _ : Fin r => Endpoint)

/-- Cumulative scalar Gaussian bridge coordinates at the original proportional times. -/
def actualMarkedBridgeScalarGaussianReadout {r : ℕ} (a : Fin r → ℝ)
    (e : ℝ) (X : Fin (r + 1) → ℝ) : EuclideanSpace ℝ (Fin r) :=
  let T := (∑ b, Real.sqrt (a b) * X b.castSucc) + Real.sqrt (1 - ∑ b, a b) * X (Fin.last r)
  WithLp.toLp 2 fun j =>
    let t := ∑ b ∈ Finset.Iio j, a b
    (∑ b ∈ Finset.Iio j, Real.sqrt (a b) * X b.castSucc) - t * T + t * e

theorem continuous_actualMarkedBridgeScalarGaussianReadout {r : ℕ} (a : Fin r → ℝ) (e : ℝ) :
    Continuous (actualMarkedBridgeScalarGaussianReadout a e) := by
  unfold actualMarkedBridgeScalarGaussianReadout
  apply (PiLp.continuous_toLp 2 (fun _ : Fin r => ℝ)).comp
  apply continuous_pi
  intro j
  have hTerm : Continuous (fun X : Fin (r + 1) → ℝ =>
      Real.sqrt (1 - ∑ b, a b) * X (Fin.last r)) :=
    continuous_const.mul (continuous_apply _)
  have hJ (b : Fin r) : Continuous (fun X : Fin (r + 1) → ℝ => Real.sqrt (a b) * X b.castSucc) :=
    continuous_const.mul (continuous_apply _)
  have hFull : Continuous (fun X : Fin (r + 1) → ℝ =>
      (∑ b, Real.sqrt (a b) * X b.castSucc) + Real.sqrt (1 - ∑ b, a b) * X (Fin.last r)) :=
    (continuous_finsetSum Finset.univ fun b _ => hJ b).add hTerm
  exact ((continuous_finsetSum (Finset.Iio j) fun b _ => hJ b).sub
    (hFull.const_mul (∑ b ∈ Finset.Iio j, a b))).add continuous_const

private theorem total_arity {r : ℕ} (w : Fin r → ℝ) (s : ℝ) (X : Blocks r × Endpoint) :
    actualMarkedBridgeGaussianTotal w s X 0 = (∑ j, w j * X.1 j 0) + s * X.2 0 := by
  simp [actualMarkedBridgeGaussianTotal, Finset.sum_apply]

/-- The arity readout of the shifted, orthogonal, original marked bridge agrees exactly with the
scalar Gaussian path computed from its original arity increments. -/
theorem actualMarkedBridgeGaussianShift_arity_readout {r : ℕ}
    (a : Fin r → ℝ) (ha : ∀ j, 0 ≤ a j) (d : ℝ × ℝ) (X : Blocks r × Endpoint) :
    let w (j : Fin r) := Real.sqrt (a j)
    let s := Real.sqrt (1 - ∑ j, a j)
    actualMarkedBridgeArityBlockValues w
      (actualMarkedBridgeGaussianShift w (actualMarkedBridgeGaussianResidual w s X) d) =
      actualMarkedBridgeScalarGaussianReadout a d.1 (actualMarkedBridgeAllGaussianArities X) := by
  intro w s
  apply PiLp.ext
  intro j
  let T := actualMarkedBridgeGaussianTotal w s X 0
  have hT : T = (∑ b, w b * X.1 b 0) + s * X.2 0 := total_arity w s X
  have hRoot (b : Fin r) : w b * w b = a b := Real.mul_self_sqrt (ha b)
  change (∑ b ∈ Finset.Iio j, w b * ((X.1 b 0 - w b * T) + w b * d.1)) =
    (∑ b ∈ Finset.Iio j, w b * actualMarkedBridgeAllGaussianArities X b.castSucc) -
      (∑ b ∈ Finset.Iio j, a b) *
        ((∑ b, w b * actualMarkedBridgeAllGaussianArities X b.castSucc) +
          s * actualMarkedBridgeAllGaussianArities X (Fin.last r)) +
      (∑ b ∈ Finset.Iio j, a b) * d.1
  simp only [actualMarkedBridgeAllGaussianArities, Fin.snoc_castSucc, Fin.snoc_last, ← hT]
  have hOne (b : Fin r) :
      w b * ((X.1 b 0 - w b * T) + w b * d.1) =
        w b * X.1 b 0 - a b * T + a b * d.1 := by
    rw [mul_add, mul_sub, ← mul_assoc (w b) (w b), ← mul_assoc (w b) (w b), hRoot]
  simp only [hOne, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]

end WP.V5.Brownian.BC.OrdinaryOffspring
