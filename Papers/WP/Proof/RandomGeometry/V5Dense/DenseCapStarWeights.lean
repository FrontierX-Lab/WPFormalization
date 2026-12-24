import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapStarPrefactor
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapIntensity
import Papers.WP.Proof.RandomGeometry.GeneralPlanarStarIntegralAsymptotics

/-! The original score-window factors of the ordered disjoint caps. -/

noncomputable section
set_option autoImplicit false

universe u v

namespace WP.V5.DenseCapCount

open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.DenseShifts WP.V5.EndpointWaists
open scoped ENNReal Topology

/-- The exact score interval, tested in the physical length coordinate. -/
def capStarScoreWindow (P : PsiTheory) (g n r : ℕ) (j : Fin r → ℕ) (s t : Fin r → ℝ) :
    Fin r → Set ℝ := fun i =>
  Ioc (capScoreRadius P g n (j i + 2) (s i)) (capScoreRadius P g n (j i + 2) (t i))

/-- The original zero-boundary ordered score rectangle is the product of
the normalized leaf marks and the exact P.1 prefactor. -/
theorem cap_star_score_base_eq (P : PsiTheory) (g n r : ℕ) (j : Fin (r+1) → ℕ)
    (hg : 2 ≤ g) (hK : (∑ i, (j i + 2)) ≤ n)
    (s t : Fin (r+1) → ℝ) (hst : ∀ i, s i ≤ t i) :
    let k := fun i => j i+2
    let kTotal := ∑ i, k i
    generalPlanarStarWindowBase P g n (r+1) k (capStarScoreWindow P g n (r+1) j s t) =
      (denseCapLabelFactor n kTotal r * shiftedRatio P g n (kTotal-(r+1))) *
        ∏ i, (t i ^ 2 - s i ^ 2) * denseCapMarkWeight P (primitiveSaddleX g n) (j i) := by
  intro k kTotal
  change (∑ i, k i) ≤ n at hK
  have hk (i : Fin (r+1)) : 2 ≤ k i := by dsimp only [k]; omega
  have hN := (Finset.single_le_sum (f:=k) (fun i _ => Nat.zero_le (k i))
    (Finset.mem_univ (0 : Fin (r+1)))).trans hK
  have hn : 2 ≤ n := (hk 0).trans hN
  let x := primitiveSaddleX g n
  let m := areaMoment P 2 x
  let Q := primitivePlanarEffectiveScale g n
  obtain ⟨hx, _, hQ, hM, hS⟩ := dense_parameters_positive P g n (by omega) hn
  let a := fun i => ((j i : ℝ)+1) / Real.sqrt m
  let lo := fun i => s i * a i
  let hi := fun i => t i * a i
  have ha (i) : 0 ≤ a i := by dsimp only [a]; positivity
  have hlh (i) : lo i ≤ hi i := mul_le_mul_of_nonneg_right (hst i) (ha i)
  have hS' : denseS P g n = Real.sqrt Q * Real.sqrt m :=
    Real.sqrt_mul hQ.le _
  have hradius (u : ℝ) (i : Fin (r+1)) :
      capScoreRadius P g n (j i+2) u = u * a i / Real.sqrt Q := by
    unfold capScoreRadius a
    rw [hS']
    push_cast
    ring
  have hWin : capStarScoreWindow P g n (r+1) j s t =
      generalPlanarStarScaledWindows (r+1) Q lo hi := by
    funext i
    simp only [capStarScoreWindow, generalPlanarStarScaledWindows, hradius, lo, hi]
  rw [hWin, general_planar_star_scaled_window_base_identity P g n (r+1) k hk hK lo hi hlh hQ,
    general_planar_star_base_identity P g n (r+1) k lo hi (by omega) hn hk,
    cap_star_relative_error_eq P g n r k hg hk hK]
  congr 1
  unfold generalPlanarStarWeight
  apply Finset.prod_congr rfl
  intro i _
  change 2*volumeModel P 0 (k i+1)/((k i).factorial:ℝ) *
    (x/(2*Real.pi^2))^(k i-2) * ((hi i)^2-(lo i)^2) = _
  rw [denseCapMarkWeight, general_planar_type_weight_add_two]
  have hij : k i - 2 = j i := by dsimp only [k]; omega
  rw [hij]
  unfold primitivePlanarWeight
  dsimp only [a, hi, lo, k, x, m] at *
  simp only [div_pow, mul_pow, Real.sq_sqrt hM.le, Nat.add_sub_cancel]
  ring

/-- The actual star boundary factor is uniformly at most (e^{rL}),
even when the leaf cusp allocations grow with the surface. -/
theorem cap_star_boundary_correction_le (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (r : ℕ) (k : Fin r → ℕ) (hk : ∀ i, 2 ≤ k i)
    (L : ℝ) (hL : 0 ≤ L) :
    generalPlanarStarBoundaryCorrection P r k L ≤ Real.exp ((r : ℝ)*L) := by
  have hv (i : Fin r) : 0 < volumeModel P 0 (k i+1) :=
    diagonal_volume_pos_nonempty P 0 _ (by omega) (by unfold Stable; have := hk i; omega)
  have hleaf (i : Fin r) :
      boundaryVolumeModel P 0 (k i+1) (generalPlanarStarLeafLengths (k i) L) ≤
        Real.exp (L/2) * volumeModel P 0 (k i+1) := by
    have hsg : Stable 0 (k i+1) := by unfold Stable; have := hk i; omega
    have hb := wpVolume_genus_zero_boundary_upper P G (k i+1) (by have := hk i; omega)
      (generalPlanarStarLeafLengths (k i) L) (generalPlanarStarLeafLengths_nonneg (k i) L hL)
    rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel P G 0 (k i+1) _ hsg
      (generalPlanarStarLeafLengths_nonneg (k i) L hL),
      WP.Geometry.cuspVolume_eq_volumeModel P G 0 (k i+1) hsg] at hb
    have hsum : (∑ j, generalPlanarStarLeafLengths (k i) L j) = L := by
      simp [generalPlanarStarLeafLengths, Fin.sum_univ_add]
    simpa only [hsum] using hb
  have hleaf0 (i : Fin r) : 0 ≤ boundaryVolumeModel P 0 (k i+1)
      (generalPlanarStarLeafLengths (k i) L) :=
    (hv i).le.trans (general_planar_star_leaf_bounds P (k i) L L hL le_rfl).1
  have hl := Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => hleaf0 i) (fun i _ => hleaf i)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_nat_mul] at hl
  have hprod : 0 < ∏ i, volumeModel P 0 (k i+1) := Finset.prod_pos (fun i _ => hv i)
  have hc : generalPlanarStarLeafCorrection P r k L ≤ Real.exp ((r : ℝ)* (L/2)) :=
    (div_le_iff₀ hprod).mpr hl
  unfold generalPlanarStarBoundaryCorrection
  apply (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

end WP.V5.DenseCapCount
