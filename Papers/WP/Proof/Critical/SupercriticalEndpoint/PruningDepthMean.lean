import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDepthOrbit
import Papers.WP.Proof.Combinatorics.RootedNonleading.Subset
import Papers.WP.Proof.Spectral.Supercritical.NestedPlanar.PhysicalBoundary
import Papers.WP.Proof.RandomGeometry.GeneralPlanarCutIntegralBound
import Papers.WP.Proof.RandomGeometry.PantsFixedOrderAsymptoticsWindows

/-! Mirzakhani's integral upper bound for the actual ordered ancestry
orbit classes at every rank and every stable allocation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z

namespace WP.V5.EndpointCuts

open WP.External WP.Critical WP.V5.DenseGeometry WP.RandomGeometry
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading WP.V5.Stage1.NestedPlanar
open MeasureTheory Set
open scoped ENNReal BigOperators

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (T : MulticurveTopology.{u, v, w, z} G H) {g n s : ℕ}

local notation "S" => qAncestrySkeleton s
local notation "U" => qAncestryPlanarVertices s
local notation "cls" => RootedOrbits T S U (fun _ => 0) (g := g) (n := n)
local notation "J" => fun a c =>
  rootedClassSet T S U (fun _ => 0) (qAncestryCuspNumbers n s a c) (g := g) (n := n)

/-- The complete selected ordered path class statistic on the original
surface, with its length coordinates in the common short window. -/
def qAncestryPathStatistic (a : Fin s → ℕ) (c : ℕ) (δ : ℝ)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  subsetStatistic T S U (fun _ => 0) (J a c) (pantsWindowTest (fun _ => Icc 0 δ)) X

/-- The actual normalized WP integral for an ordered path allocation is
bounded by its source coefficient term, with no rank-dependent loss
other than the product of twist and boundary factors. -/
theorem qAncestryPathStatistic_mean_le
    (MI : MirzakhaniIntegration G H T) (hg : 3 ≤ g) (a : Fin s → ℕ) (c : ℕ)
    (ha : ∀ i, 1 ≤ a i) (hc : 2 ≤ c) (hK : (∑ i, a i) + c ≤ n) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    let K := (∑ i, a i) + c
    (∫⁻ X, qAncestryPathStatistic T a c δ X ∂wpProbability G g n) ≤
      ENNReal.ofReal ((δ ^ 2 * Real.exp δ / (2 * physicalP)) ^ (s + 1) *
        ((n : ℝ) * (∏ i, realCoeff (iteratedDeriv 2 (Phi P 0)) (a i)) *
          realCoeff (iteratedDeriv 1 (Phi P 0)) c *
          (realCoeff (iteratedDeriv 1 (Phi P g)) (n - K) /
            realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1)))) := by
  let K := (∑ i, a i) + c
  have hn : 1 ≤ n := by have h : c ≤ K := Nat.le_add_left _ _; omega
  let pref : ℝ := ((n : ℝ) / physicalP ^ (s + 1)) *
    (∏ i, realCoeff (iteratedDeriv 2 (Phi P 0)) (a i)) *
    realCoeff (iteratedDeriv 1 (Phi P 0)) c *
    (realCoeff (iteratedDeriv 1 (Phi P g)) (n - K) /
      realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1))
  let E := Real.exp (((s + 1 : ℕ) : ℝ) * δ)
  have hV : 0 ≤ cuspVolume G g n := ENNReal.toReal_nonneg
  have hzero := qAncestry_class_zero_prefactor_upper T (g := g) (by omega) a c ha hc hK
  change (∑ o ∈ J a c, (T.cut o.val).volumeProduct G (fun _ => 0)) / cuspVolume G g n ≤
    pref at hzero
  have hvol (o : cls) (x : Fin (s + 1) → ℝ) :
      0 ≤ (T.cut o.val).volumeProduct G x :=
    Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  have hpref : 0 ≤ pref :=
    (div_nonneg (Finset.sum_nonneg fun o _ => hvol o _) hV).trans hzero
  have hW (x : Fin (s + 1) → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ δ) :
      (∑ o ∈ J a c, (T.cut o.val).volumeProduct G x) / cuspVolume G g n ≤ E * pref := by
    have hsum : (∑ i, x i) ≤ (((s + 1 : ℕ) : ℝ) * δ) := by
      calc
        _ ≤ ∑ _ : Fin (s + 1), δ := Finset.sum_le_sum (fun i _ => (hx i).2)
        _ = _ := by simp [nsmul_eq_mul]
    calc
      _ ≤ (∑ o ∈ J a c, E * (T.cut o.val).volumeProduct G (fun _ => 0)) /
          cuspVolume G g n := by
        apply div_le_div_of_nonneg_right _ hV
        apply Finset.sum_le_sum
        intro o _
        exact (actual_cut_volume_product_boundary_upper G (T.cut o.val) (T.cut_stable o.val)
          (CutGraphData.boundaryCount_pos (T.cut o.val) (by omega) (T.cut_connected o.val))
          x (fun i => (hx i).1)).trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum) (hvol o _))
      _ = E * ((∑ o ∈ J a c, (T.cut o.val).volumeProduct G (fun _ => 0)) /
          cuspVolume G g n) := by rw [← Finset.mul_sum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hzero (Real.exp_pos _).le
  let I : Fin (s + 1) → Set ℝ := fun _ => Icc 0 δ
  change (∫⁻ X, subsetStatistic T S U (fun _ => 0) (J a c) (pantsWindowTest I) X
    ∂wpProbability G g n) ≤ _
  apply (actual_subset_probability_integral_le T S U (fun _ => 0) (J a c) MI hg hn
    _ (pantsWindowTest_measurable I (fun _ => measurableSet_Icc))).trans
  refine (physical_window_lintegral_le_const _ I δ (E * pref) hδ
    (mul_nonneg (Real.exp_pos _).le hpref) (fun _ => subset_rfl) hW).trans_eq ?_
  congr 1
  unfold E pref K
  rw [Real.exp_nat_mul]
  simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

end WP.V5.EndpointCuts
