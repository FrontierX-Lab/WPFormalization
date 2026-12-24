import Papers.WP.Proof.External.Classical.ActualCurvePullbackTests
import Papers.WP.Proof.External.Classical.ActualForgetfulFromPairingTests

/-! Extract the pushforward conditions from the three tests of complementary
degree on a chart presentation of the forgetful morphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.External.TopPairing
open WP.Geometry.Cohomology
variable {g n : ℕ} {I J A B : Type}
  {C : OpenSmoothChartArrows I A (RealChartPoint (2 * dimension g (n + 1)))}
  {D : OpenSmoothChartArrows J B (RealChartPoint (2 * dimension g n))}
  (F : OpenSmoothChartMap C D)
  (T : C.evenClass (dimension g (n + 1)) →ₗ[ℝ] ℝ)
  (U : D.evenClass (dimension g n) →ₗ[ℝ] ℝ)

local notation "incC" => DirectSum.of C.evenClass 1
local notation "incD" => DirectSum.of D.evenClass 1
local notation "IC" => C.integrateEven (dimension g (n + 1)) T
local notation "ID" => D.integrateEven (dimension g n) U

set_option synthInstance.maxHeartbeats 240000 in
-- The finite-dimensional condition is on the base, with its actual quotient module.
set_option maxHeartbeats 6000000 in
-- Check the full dependent class data before passing to the adjoint on the base.
theorem forgetfulAt_of_complementary_degrees (hs : Stable g n)
    (k w : D.evenClass 1) (p : Fin n → D.evenClass 1) (hw : w = (2 * Real.pi ^ 2) • k)
    (k' w' : C.evenClass 1) (p' : Fin (n + 1) → C.evenClass 1)
    (hw' : w' = (2 * Real.pi ^ 2) • k') (E : Fin n → C.evenClass 1)
    [FiniteDimensional ℝ D.evenCohomologyRing] (h : (productPairing ID).Nondegenerate)
    (hd : ∀ x : D.evenClass (dimension g n), IC (incC (p' 0) *
      F.evenRingPullback (DirectSum.of D.evenClass (dimension g n) x)) =
        (2 * (g : ℝ) - 2 + n) * ID (DirectSum.of D.evenClass (dimension g n) x))
    (hk : ∀ i, 1 + i = dimension g n → ∀ x : D.evenClass i,
      IC (incC (p' 0) ^ 2 * F.evenRingPullback (DirectSum.of D.evenClass i x)) =
        ID (incD k * DirectSum.of D.evenClass i x))
    (he : ∀ i, ∀ x : D.evenClass (dimension g n), IC (incC (E i) *
      F.evenRingPullback (DirectSum.of D.evenClass (dimension g n) x)) =
        ID (DirectSum.of D.evenClass (dimension g n) x))
    (hl : incC k' = F.evenRingPullback (incD k) + incC (p' 0))
    (hold : ∀ i : Fin n, incC (p' i.succ) = F.evenRingPullback (incD (p i)) + incC (E i))
    (hself : ∀ i : Fin n, incC (E i) * incC (p' i.succ) = 0)
    (hdis : ∀ i j, i ≠ j → incC (E i) * incC (E j) = 0)
    (hnew : ∀ i, incC (p' 0) * incC (E i) = 0) :
    ForgetfulAt (D.actualDMClasses (g := g) U k w p hw)
      (C.actualDMClasses (g := g) T k' w' p' hw') := by
  have hd' : dimension g (n + 1) = dimension g n + 1 := by
    unfold Stable at hs
    unfold dimension
    omega
  apply forgetfulAt_of_pairingTests
  refine ⟨inferInstanceAs (FiniteDimensional ℝ D.evenCohomologyRing), h, F.evenAlgebraPullback,
    fun i => incC (E i), F.integral_pullback_zero T hd',
    F.integral_pullback_degree T U hd' (p' 0) _ hd,
    F.integral_pullback_square T U hd' (p' 0) k hk, ?_, hl, hold, hself, hdis, hnew⟩
  intro i a
  exact (F.integral_pullback_degree T U hd' (E i) 1 (fun x =>
    (he i x).trans (one_mul _).symm) a).trans (one_mul _)

end WP.External.TopPairing
