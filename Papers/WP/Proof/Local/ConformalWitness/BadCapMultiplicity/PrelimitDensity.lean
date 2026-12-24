import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.CauchyKernel
import Papers.WP.Proof.Local.ParabolicMean.Arithmetic
import Papers.WP.Proof.Local.V5Parameters
import Papers.WP.Proof.Coefficients.V5CompactCapRoot.Terms
import Papers.WP.Proof.RandomGeometry.GeneralPlanarDensitySaddle

/-! The actual fixed-cusp-count one-waist source first moment in (X.2).
The same genus root and the physical one-edge volumes are retained. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped Classical Topology
universe u v w z

namespace WP.V5.Local.ConformalWitness.BadCapMultiplicity

open WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar WP.V5.Local.ParabolicMean
open WP.V5.Stage1.CompactCapRoot WP.V5.Stage1.MovingRoot
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph

/-- The literal (X.2) prelimit density using the physical root and cap
volumes in their native cusp-first labels. -/
def prelimitCapWaistDensity (P : PsiTheory) (g n k : ℕ) (L : ℝ) : ℝ :=
  (n.choose k : ℝ) * L * oneBoundaryEnd P 0 k L * oneBoundaryEnd P g (n - k) L /
    (physicalArea g n * volumeModel P g n)

private lemma choose_coefficient (n k : ℕ) :
    (n.choose k : ℝ) = (n.descFactorial k : ℝ) / (k.factorial : ℝ) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

/-- The precise per-area fixed-cusp-count mean on the original WP volume
law equals the integral of the prelimit density in (X.2). -/
theorem actual_fixed_cap_waist_count_mean (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
    (MI : MirzakhaniIntegration G H T) (g n k : ℕ) (hg : 2 ≤ g) (hk : 2 ≤ k)
    (R : ℝ) (hR : 0 ≤ R) :
    (∫ X : G.Moduli g n (fun _ => 0), (H.planarCount X k R : ℝ) ∂wpProbability G g n) /
      physicalArea g n = ∫ L in 0..R, prelimitCapWaistDensity P g n k L := by
  rw [WP.V5.Stage1.SinglePlanar.single_planar_mean_all_allocations G H T MI hg k R,
    ite_eq_left hk]
  simp only [generalPlanarStarWindowCut, Fintype.sum_unique, Fintype.prod_unique,
    single_star_integral_scalar]
  rw [intervalIntegral.integral_of_le hR, ← integral_Icc_eq_integral_Ioc]
  simp only [div_eq_mul_inv]
  rw [← integral_const_mul, ← integral_mul_const]
  apply integral_congr_ae
  exact Eventually.of_forall fun L => by
    unfold prelimitCapWaistDensity
    rw [choose_coefficient]
    ring

/-- Exact extraction of the single printed (X.2) coefficient before taking
any limit. The actual normalized moving root is at degree k. -/
theorem actual_fixed_cap_waist_density_factor (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n k : ℕ) (hg : 2 ≤ g) (hk : 2 ≤ k) (hkn : k ≤ n) (L : ℝ) (hL : 0 ≤ L) :
    prelimitCapWaistDensity P g n k L =
      ((n : ℝ) / physicalArea g n / (localP * primitiveSaddleX g n)) *
        L * boundaryProfile ((n : ℝ) / (g : ℝ)) L *
        (boundaryCoefficient P G 0 1 (fun _ => L) k * primitiveSaddleX g n ^ k) *
        rootTerm P G g n 0 1 (fun _ => L) k := by
  let x := primitiveSaddleX g n
  have hx : x ≠ 0 := (general_planar_saddle_mem g n (by omega) (hk.trans hkn)).1.ne'
  have hc := planar_density_term_coefficient P G g n k hg (by omega) hk hkn L hL
  have hparent : realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) ≠ 0 :=
    (WP.V5.Stage1.GraphCoefficient.marked_coefficient_pos P g 1 (n - 1) (by omega)
      (by unfold WP.Stable; omega)).ne'
  have hpow : x ^ ((k : ℤ) - (1 : ℤ)) = x ^ k / x := by
    rw [zpow_sub₀ hx, zpow_natCast, zpow_one]
  have hb := (WP.boundaryFactor_pos (WP.densityY ((n : ℝ) / (g : ℝ))) L).ne'
  calc
    _ = (L / physicalArea g n) *
        ((n.descFactorial k : ℝ) / (volumeModel P g n * (k.factorial : ℝ)) *
          oneBoundaryEnd P g (n - k) L * oneBoundaryEnd P 0 k L) := by
      unfold prelimitCapWaistDensity
      rw [choose_coefficient]
      ring
    _ = _ := by
      rw [hc, rootTerm, Nat.zero_add, ite_eq_left hkn, normalizedMovingRoot]
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_one, parentBoundaryProduct,
        Fin.prod_univ_one, boundaryProfile, localP]
      change _ = (n : ℝ) / physicalArea g n / (2 * Real.pi ^ 2 * x) * L *
        WP.boundaryFactor (WP.densityY ((n : ℝ) / (g : ℝ))) L *
        (boundaryCoefficient P G 0 1 (fun _ => L) k * x ^ k) *
        (boundaryCoefficient P G g 1 (fun _ => L) (n - k) /
          (x ^ ((k : ℤ) - 1) * realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) *
            WP.boundaryFactor (WP.densityY ((n : ℝ) / (g : ℝ))) L))
      rw [hpow]
      field_simp [hx, hparent, hb, Real.pi_ne_zero]

end WP.V5.Local.ConformalWitness.BadCapMultiplicity
