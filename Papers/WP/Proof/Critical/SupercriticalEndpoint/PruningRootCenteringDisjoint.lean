import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningHighRetainedMoment
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedCentralComponent
import Papers.WP.Proof.Geometry.TwoPlanarCapLeading.Catalog

/-! The original disjoint two-cap contribution to the root-centering term of (Q.7). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v w z

open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace WP.V5.Stage1.PruningRootCenteringDisjoint

open WP WP.Critical WP.External WP.RandomGeometry WP.RandomGeometry.PlanarCut
open WP.V5.DenseGeometry WP.V5.DenseM2 WP.V5.DensePositiveMoments
open WP.V5.Stage1.NestedPlanar WP.V5.Stage1.NestedPlanarOrbits

private def twoCapTypes (a b : ℕ) : Fin 2 → ℕ := ![a, b]

private theorem two_cap_types_stable (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∀ i, 2 ≤ twoCapTypes a b i := by
  intro i
  fin_cases i <;> assumption

private def twoCapVolume (P : PsiTheory) (g n a b : ℕ) : ℝ :=
  volumeModel P g (n - (a + b) + 2) * volumeModel P 0 (a + 1) * volumeModel P 0 (b + 1)

private def twoCapPrefactor (P : PsiTheory) (g n a b : ℕ) : ℝ :=
  ((n.descFactorial (a + b) : ℝ) / ((a.factorial : ℝ) * (b.factorial : ℝ))) /
    volumeModel P g n * twoCapVolume P g n a b

private theorem two_cap_volume_nonneg (P : PsiTheory) (g n a b : ℕ)
    (hg : 2 ≤ g) (ha : 2 ≤ a) (hb : 2 ≤ b) : 0 ≤ twoCapVolume P g n a b := by
  have hr := (diagonal_volume_pos_nonempty P g (n - (a + b) + 2)
    (by omega) (by unfold Stable; omega)).le
  have h₀ := (diagonal_volume_pos_nonempty P 0 (a + 1)
    (by omega) (by unfold Stable; omega)).le
  have h₁ := (diagonal_volume_pos_nonempty P 0 (b + 1)
    (by omega) (by unfold Stable; omega)).le
  unfold twoCapVolume
  positivity

private theorem two_cap_prefactor_nonneg (P : PsiTheory) (g n a b : ℕ)
    (hg : 2 ≤ g) (hn : 1 ≤ n) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    0 ≤ twoCapPrefactor P g n a b := by
  have hv := (diagonal_volume_pos_nonempty P g n hn (by unfold Stable; omega)).le
  have hvol := two_cap_volume_nonneg P g n a b hg ha hb
  unfold twoCapPrefactor
  positivity

/-- Keep both original positive boundary lengths in the volume comparison
before enlarging either integration window. -/
private theorem two_cap_boundary_volume_le (P : PsiTheory) (g n a b : ℕ)
    (hg : 2 ≤ g) (ha : 2 ≤ a) (hb : 2 ≤ b) (δ : ℝ) (x : Fin 2 → ℝ)
    (hx : ∀ i, x i ∈ Icc 0 δ) :
    generalPlanarStarVolumeIntegrand P g n 2 (twoCapTypes a b) x ≤
      Real.exp (2 * δ) * twoCapVolume P g n a b := by
  let r : ℕ := n - (a + b)
  have hr := boundaryVolumeModel_stable_upper P g (r + 2) (by dsimp [r]; unfold Stable; omega)
    (by omega) (Fin.append (fun _ : Fin r => 0) x) (by
      intro i
      refine Fin.addCases (fun _ => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
      · rw [Fin.append_right]
        exact (hx j).1)
  have hl (k : ℕ) (hk : 2 ≤ k) (t : ℝ) (ht : 0 ≤ t) :
      boundaryVolumeModel P 0 (k + 1) (generalPlanarStarLeafLengths k t) ≤
        Real.exp (t / 2) * volumeModel P 0 (k + 1) := by
    have h := boundaryVolumeModel_stable_upper P 0 (k + 1) (by unfold Stable; omega)
      (by omega) (generalPlanarStarLeafLengths k t) (by
        intro i
        refine Fin.addCases (fun _ => ?_) (fun j => ?_) i
        · simp [generalPlanarStarLeafLengths]
        · simpa [generalPlanarStarLeafLengths] using ht)
    simpa [generalPlanarStarLeafLengths, Fin.sum_univ_add] using h
  have hr' :
      boundaryVolumeModel P g (r + 2) (Fin.append (fun _ : Fin r => 0) x) ≤
        Real.exp ((x 0 + x 1) / 2) * volumeModel P g (r + 2) := by
    simpa [Fin.sum_univ_add, Fin.sum_univ_two] using hr
  have hL (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ boundaryVolumeModel P 0 (k + 1) (generalPlanarStarLeafLengths k t) :=
    (volumeModel_nonneg_nonempty P 0 _ (by omega)).trans
      (general_planar_star_leaf_bounds P k t t ht le_rfl).1
  have hv := two_cap_volume_nonneg P g n a b hg ha hb
  have hr₀ := (diagonal_volume_pos_nonempty P g (r + 2) (by omega)
    (by dsimp [r]; unfold Stable; omega)).le
  have hl₀ := (diagonal_volume_pos_nonempty P 0 (a + 1) (by omega) (by unfold Stable; omega)).le
  unfold generalPlanarStarVolumeIntegrand
  simp only [Fin.prod_univ_two]
  change boundaryVolumeModel P g (r + 2) (Fin.append (fun _ : Fin r => 0) x) *
    (boundaryVolumeModel P 0 (a + 1) (generalPlanarStarLeafLengths a (x 0)) *
      boundaryVolumeModel P 0 (b + 1) (generalPlanarStarLeafLengths b (x 1))) ≤ _
  calc
    _ ≤ (Real.exp ((x 0 + x 1) / 2) * volumeModel P g (r + 2)) *
        ((Real.exp (x 0 / 2) * volumeModel P 0 (a + 1)) *
          (Real.exp (x 1 / 2) * volumeModel P 0 (b + 1))) := by
      apply mul_le_mul hr' _ (mul_nonneg (hL _ _ (hx 0).1) (hL _ _ (hx 1).1)) (by positivity)
      exact mul_le_mul (hl a ha _ (hx 0).1) (hl b hb _ (hx 1).1) (hL _ _ (hx 1).1) (by positivity)
    _ = Real.exp (x 0 + x 1) * twoCapVolume P g n a b := by
      rw [show x 0 + x 1 = (x 0 + x 1) / 2 + (x 0 / 2 + x 1 / 2) by ring,
        Real.exp_add, Real.exp_add]
      unfold twoCapVolume
      dsimp only [r]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [(hx 0).2, (hx 1).2])) hv

/-- Exact ordered two-cap normalization. The remaining genus root has two
geodesic ends, giving the factor `n * (n-a-b+1)` after the factorial shift. -/
private theorem two_cap_prefactor_coefficient (P : PsiTheory) (g n a b : ℕ)
    (hg : 2 ≤ g) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a + b ≤ n) :
    twoCapPrefactor P g n a b =
      (n : ℝ) * ((n - (a + b) + 1 : ℕ) : ℝ) *
        primitivePlanarWeight P a * primitivePlanarWeight P b / physicalP ^ 2 *
        (realCoeff (iteratedDeriv 1 (Phi P g)) (n - (a + b) + 1) /
          realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1)) := by
  let m := n - (a + b)
  have hn : 1 ≤ n := by omega
  have hnz : volumeModel P g n ≠ 0 :=
    (diagonal_volume_pos_nonempty P g n hn (by unfold Stable; omega)).ne'
  have hP : physicalP ≠ 0 := by unfold physicalP; positivity
  have hbase : (2 * Real.pi ^ 2 : ℝ) = physicalP := rfl
  have hdim : dimension g n = dimension g (m + 2) + (a - 2) + (b - 2) + 2 := by
    dsimp [m]
    unfold dimension
    omega
  have hp : physicalP ^ dimension g n =
      physicalP ^ dimension g (m + 2) * physicalP ^ (a - 2) * physicalP ^ (b - 2) *
        physicalP ^ 2 := by
    rw [hdim, pow_add, pow_add, pow_add]
  have hfact : (n.descFactorial (a + b) : ℝ) * ((m + 1).factorial : ℝ) =
      (n : ℝ) * ((m + 1 : ℕ) : ℝ) * ((n - 1).factorial : ℝ) := by
    have h := Nat.factorial_mul_descFactorial hab
    have hn' : n.factorial = n * (n - 1).factorial := by
      cases n with
      | zero => omega
      | succ n => simp [Nat.factorial_succ]
    rw [hn'] at h
    have h' : n.descFactorial (a + b) * (m + 1).factorial =
        n * (m + 1) * (n - 1).factorial := by
      rw [Nat.factorial_succ, mul_left_comm, mul_comm (n.descFactorial (a + b)), h,
        mul_left_comm, mul_assoc]
    exact_mod_cast h'
  unfold twoCapPrefactor twoCapVolume primitivePlanarWeight
  rw [marked_one_realCoeff_volume, marked_one_realCoeff_volume, Nat.sub_add_cancel hn]
  change _ = (n : ℝ) * ((m + 1 : ℕ) : ℝ) * _ * _ / _ * _
  rw [hbase, hp]
  field_simp [hP, hnz]
  linear_combination
    (volumeModel P g (m + 2) * volumeModel P 0 (a + 1) * volumeModel P 0 (b + 1) *
      physicalP ^ dimension g (m + 2)) * hfact

private theorem two_cap_prefactor_upper (P : PsiTheory) (g n a b : ℕ)
    (hg : 2 ≤ g) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a + b ≤ n)
    (x : ℝ) (hx : 0 ≤ x)
    (hc : realCoeff (iteratedDeriv 1 (Phi P g)) (n - (a + b) + 1) /
        realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) ≤ 3 * x ^ (a + b - 2)) :
    twoCapPrefactor P g n a b ≤
      (n : ℝ) ^ 2 * (3 * x ^ 2 / (4 * physicalP ^ 2)) *
        generalPlanarTypeWeight P a x * generalPlanarTypeWeight P b x := by
  have hPa : 0 ≤ primitivePlanarWeight P a := by
    simpa only [Nat.sub_add_cancel ha] using primitive_planar_weight_nonneg P (a - 2)
  have hPb : 0 ≤ primitivePlanarWeight P b := by
    simpa only [Nat.sub_add_cancel hb] using primitive_planar_weight_nonneg P (b - 2)
  have hm : ((n - (a + b) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show n - (a + b) + 1 ≤ n by omega)
  calc
    _ ≤ (n : ℝ) * ((n - (a + b) + 1 : ℕ) : ℝ) *
        primitivePlanarWeight P a * primitivePlanarWeight P b / physicalP ^ 2 *
          (3 * x ^ (a + b - 2)) := by
      rw [two_cap_prefactor_coefficient P g n a b hg ha hb hab]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ (n : ℝ) * (n : ℝ) * primitivePlanarWeight P a * primitivePlanarWeight P b /
        physicalP ^ 2 * (3 * x ^ (a + b - 2)) := by gcongr
    _ = _ := by
      rw [generalPlanarTypeWeight, generalPlanarTypeWeight, ite_eq_left ha, ite_eq_left hb]
      rw [show a + b - 2 = a - 2 + (b - 2) + 2 by omega, pow_add, pow_add]
      ring

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (T : MulticurveTopology.{u, v, w, z} G H) {g n : ℕ}

/-- A two-cap star weighted by the high descendant cusp fraction squared
and the physical retained-to-high length ratio. The high cap is in slot 0. -/
def disjointRootCenteringStatisticOfType (a b : ℕ) (τ δ : ℝ)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ENNReal.ofReal (((a : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2) *
    generalPlanarStarWindowSum T g n 2 (twoCapTypes a b)
      (highRetainedLengthMark δ (min δ (physicalP * τ * ((b : ℝ) - 1)))) X

theorem disjointRootCenteringStatisticOfType_measurable (MI : MirzakhaniIntegration G H T)
    (a b : ℕ) (τ δ : ℝ) :
    Measurable (disjointRootCenteringStatisticOfType T (g := g) (n := n) a b τ δ) := by
  unfold disjointRootCenteringStatisticOfType generalPlanarStarWindowSum
  exact measurable_const.mul (Measurable.tsum fun o =>
    MI.orbitSum_measurable o.val _ (highRetainedLengthMark_measurable _ _))

private theorem disjoint_type_lintegral_le (MI : MirzakhaniIntegration G H T)
    (hg : 3 ≤ g) (hn : 1 ≤ n) (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (τ δ : ℝ) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) :
    (∫⁻ X, disjointRootCenteringStatisticOfType T (g := g) (n := n) a b τ δ X
      ∂wpProbability G g n) ≤
      ENNReal.ofReal (Real.exp (2 * δ) * δ * (physicalP * τ) ^ 3 *
        (twoCapPrefactor P g n a b * ((a : ℝ) - 1) ^ 2 * ((b : ℝ) - 1) ^ 3 /
          (n : ℝ) ^ 2)) := by
  let L := min δ (physicalP * τ * ((b : ℝ) - 1))
  let B := Real.exp (2 * δ) * twoCapVolume P g n a b
  let w := ((a : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2
  let F := highRetainedLengthMark δ L
  have hF : Measurable F := highRetainedLengthMark_measurable _ _
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hL : 0 ≤ L := le_min hδ (mul_nonneg
    (mul_nonneg (by unfold physicalP; positivity) hτ) (by linarith only [hb']))
  have hB : 0 ≤ B :=
    mul_nonneg (Real.exp_pos _).le (two_cap_volume_nonneg P g n a b (by omega) ha hb)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hV : 0 < volumeModel P g n := diagonal_volume_pos_nonempty P g n hn (by unfold Stable; omega)
  have hmass : G.wpMeasure g n (fun _ => 0) univ = ENNReal.ofReal (volumeModel P g n) := by
    rw [← WP.Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable; omega)]
    exact (ENNReal.ofReal_toReal (G.finite_volume g n _ (by unfold Stable; omega) (fun _ => le_rfl))).symm
  have hcard : (Fintype.card (GeneralPlanarStarOrbit T g n 2 (twoCapTypes a b)) : ℝ≥0∞) =
      ENNReal.ofReal ((n.descFactorial (a + b) : ℝ) / ((a.factorial : ℝ) * (b.factorial : ℝ))) := by
    have h := generalPlanarStarOrbit_card_real T g n 2 (twoCapTypes a b) (by omega)
      (two_cap_types_stable a b ha hb)
    simpa only [Fin.sum_univ_two, Fin.prod_univ_two, ENNReal.ofReal_natCast,
      twoCapTypes, Matrix.cons_val_zero, Matrix.cons_val_one] using
      congrArg ENNReal.ofReal h
  change (∫⁻ X, ENNReal.ofReal w * generalPlanarStarWindowSum T g n 2
    (twoCapTypes a b) F X ∂wpProbability G g n) ≤ _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    generalPlanarStar_probability_lintegral T MI (by omega) (two_cap_types_stable a b ha hb)
      (by intro h; cases Prod.mk.inj h; omega) F hF,
    hmass, ← ENNReal.ofReal_inv_of_pos hV, hcard]
  unfold generalPlanarStarOrthantIntegral
  have hker := high_retained_length_kernel_le
    (generalPlanarStarVolumeIntegrand P g n 2 (twoCapTypes a b)) δ L B hδ hB (by
    intro x hx₀ hx₁
    apply two_cap_boundary_volume_le P g n a b (by omega) ha hb δ x
    intro i
    fin_cases i
    · exact ⟨hx₀.1.le, hx₀.2⟩
    · exact ⟨hx₁.1.le, hx₁.2.trans (min_le_left _ _)⟩)
  calc
    _ ≤ ENNReal.ofReal w * (ENNReal.ofReal (volumeModel P g n)⁻¹ *
        ENNReal.ofReal ((n.descFactorial (a + b) : ℝ) / ((a.factorial : ℝ) * (b.factorial : ℝ))) *
        ENNReal.ofReal (B * δ * (physicalP * τ * ((b : ℝ) - 1)) ^ 3)) := by
      have hL' : L ≤ physicalP * τ * ((b : ℝ) - 1) := min_le_right _ _
      have hu := hker.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hL' 3) (mul_nonneg hB hδ)))
      gcongr
    _ = _ := by
      have hCard : 0 ≤ (n.descFactorial (a + b) : ℝ) / ((a.factorial : ℝ) * (b.factorial : ℝ)) :=
        div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hV.le), ← ENNReal.ofReal_mul
        (mul_nonneg (inv_nonneg.mpr hV.le) hCard), ← ENNReal.ofReal_mul hw]
      congr 1
      dsimp [B, w, twoCapPrefactor]
      ring

/-- All disjoint two-cap allocations on the original WP surface.
Each weighted curve pair carries its own ordered cusp allocation. -/
def disjointRootCenteringStatistic (τ δ : ℝ)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ j : Fin n, ∑ k : Fin n, if j.val + 2 + (k.val + 2) ≤ n then
    disjointRootCenteringStatisticOfType T (j.val + 2) (k.val + 2) τ δ X else 0

theorem disjointRootCenteringStatistic_measurable (MI : MirzakhaniIntegration G H T)
    (τ δ : ℝ) : Measurable (disjointRootCenteringStatistic T (g := g) (n := n) τ δ) := by
  unfold disjointRootCenteringStatistic
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro k _
  split_ifs
  · exact disjointRootCenteringStatisticOfType_measurable T MI _ _ τ δ
  · exact measurable_const

private theorem disjoint_centering_le_moments (MI : MirzakhaniIntegration G H T)
    (hg : 3 ≤ g) (hn : 1 ≤ n) (x : ℝ) (hx : 0 ≤ x)
    (hc : ∀ j : ℕ, j ≤ n - 1 →
      realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1 - j) /
        realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) ≤ 3 * x ^ j)
    (τ δ : ℝ) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) :
    (∫⁻ X, disjointRootCenteringStatistic T (g := g) (n := n) τ δ X
      ∂wpProbability G g n) ≤
      ENNReal.ofReal ((Real.exp (2 * δ) * δ * (physicalP * τ) ^ 3 * (3 * x ^ 2 / (4 * physicalP ^ 2))) *
        (retainedTypeMoment P x n 2 * retainedTypeMoment P x n 3)) := by
  let f (j k : Fin n) (X : G.Moduli g n (fun _ => 0)) :=
    if j.val + 2 + (k.val + 2) ≤ n then
      disjointRootCenteringStatisticOfType T (j.val + 2) (k.val + 2) τ δ X else 0
  let w (p : ℕ) (j : Fin n) : ℝ :=
    ((j.val : ℝ) + 1) ^ p * generalPlanarTypeWeight P (j.val + 2) x
  let B := Real.exp (2 * δ) * δ * (physicalP * τ) ^ 3 * (3 * x ^ 2 / (4 * physicalP ^ 2))
  have hw (p : ℕ) (j : Fin n) : 0 ≤ w p j := by
    unfold w
    exact mul_nonneg (by positivity) (general_planar_type_weight_nonneg P _ _ hx)
  have hB : 0 ≤ B := by dsimp [B, physicalP]; positivity
  have hF (j k : Fin n) : Measurable (f j k) := by
    dsimp only [f]
    split_ifs
    · exact disjointRootCenteringStatisticOfType_measurable T MI _ _ τ δ
    · exact measurable_const
  have hi (j k : Fin n) :
      (∫⁻ X, f j k X ∂wpProbability G g n) ≤ ENNReal.ofReal (B * (w 2 j * w 3 k)) := by
    dsimp only [f]
    split_ifs with h
    · let a := j.val + 2
      let b := k.val + 2
      have ha : 2 ≤ a := by dsimp [a]; omega
      have hb : 2 ≤ b := by dsimp [b]; omega
      have hab : a + b ≤ n := h
      have hcoeff := hc (a + b - 2) (by omega)
      rw [show n - 1 - (a + b - 2) = n - (a + b) + 1 by omega] at hcoeff
      have hbase := disjoint_type_lintegral_le T MI hg hn a b ha hb τ δ hτ hδ
      refine hbase.trans (ENNReal.ofReal_le_ofReal ?_)
      have hP := two_cap_prefactor_upper P g n a b (by omega) ha hb hab x hx hcoeff
      let D := Real.exp (2 * δ) * δ * (physicalP * τ) ^ 3
      have hD : 0 ≤ D := by dsimp [D, physicalP]; positivity
      have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
      have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
      have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      calc
        _ ≤ D * (((n : ℝ) ^ 2 * (3 * x ^ 2 / (4 * physicalP ^ 2)) *
            generalPlanarTypeWeight P a x * generalPlanarTypeWeight P b x) *
              ((a : ℝ) - 1) ^ 2 * ((b : ℝ) - 1) ^ 3 / (n : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hD
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (sq_nonneg _))
            (pow_nonneg (by linarith) _)
        _ = _ := by
          dsimp only [D, B, w, a, b]
          push_cast
          field_simp
          ring
    · simp
  change (∫⁻ X, (∑ j : Fin n, ∑ k : Fin n, f j k X) ∂wpProbability G g n) ≤ _
  rw [lintegral_finsetSum _ (fun j _ => Finset.measurable_sum _ (fun k _ => hF j k))]
  simp_rw [lintegral_finsetSum _ (fun k _ => hF _ k)]
  have hprod (j k : Fin n) : 0 ≤ B * (w 2 j * w 3 k) :=
    mul_nonneg hB (mul_nonneg (hw _ _) (hw _ _))
  calc
    _ ≤ ∑ j : Fin n, ∑ k : Fin n, ENNReal.ofReal (B * (w 2 j * w 3 k)) :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun k _ => hi j k))
    _ = ENNReal.ofReal (∑ j : Fin n, ∑ k : Fin n, B * (w 2 j * w 3 k)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => hprod j k))]
      exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_sum_of_nonneg (fun k _ => hprod j k)).symm
    _ = _ := by
      simp_rw [← Finset.mul_sum]
      congr 1
      change _ = B * ((∑ j : Fin n, w 2 j) * ∑ k : Fin n, w 3 k)
      rw [Finset.sum_mul]

/-- The original WP disjoint root-centering mean is at most
`C δ τ³ ε⁻²`. The simultaneous joint volume gives the factor `n²`,
which cancels the squared total-mass normalization. -/
theorem actual_disjoint_root_centering_mean_upper_uniform (MI : MirzakhaniIntegration G H T) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ → ℕ, DenseGrowth n → ∀ᶠ g in atTop, ∀ τ δ : ℝ, 0 ≤ τ → 0 ≤ δ → δ ≤ 1 →
      (∫⁻ X, disjointRootCenteringStatistic T (g := g) (n := n g) τ δ X
        ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (C * δ * τ ^ 3 * (denseEpsilon g (n g)) ^ (-(2 : ℝ))) := by
  obtain ⟨C₂, hC₂, hM₂⟩ := actual_moment_critical_bound P 2 (by norm_num)
  obtain ⟨C₃, hC₃, hM₃⟩ := actual_moment_critical_bound P 3 (by norm_num)
  have hxC := Analysis.critical_x_pos
  have hP : 0 < physicalP := by unfold physicalP; positivity
  let B := 3 * xCritical ^ 2 / (4 * physicalP ^ 2)
  refine ⟨Real.exp 2 * physicalP ^ 3 * B * C₂ * C₃, by dsimp [B]; positivity, ?_⟩
  intro n hn
  have ht := DenseShifts.dense_saddle_tendsto_left n hn
  have hninf := DenseShifts.dense_cusps_tendsto n hn
  filter_upwards [eventually_ge_atTop 3, hninf.eventually_ge_atTop 1,
    primitive_coefficient_ratio_eventually P n hninf,
    ht.eventually hM₂, ht.eventually hM₃] with g hg hng hc hm₂ hm₃
  intro τ δ hτ hδ hδ₁
  let x := primitiveSaddleX g (n g)
  let ε := denseEpsilon g (n g)
  let M := retainedTypeMoment P x (n g)
  have hx : x ∈ Ico (0 : ℝ) xCritical := ⟨hc.1.1.le, hc.1.2⟩
  have hε : 0 < ε := sub_pos.mpr ((div_lt_one hxC).mpr hx.2)
  have hM p : 0 ≤ M p := Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (by positivity) (general_planar_type_weight_nonneg P _ _ hx.1))
  have h₂ : M 2 ≤ C₂ * ε ^ (-(1 / 2) : ℝ) := by
    apply (retained_type_moment_le_areaMoment P x hx _ 2 (by norm_num)).trans
    convert hm₂ using 1; norm_num [ε, denseEpsilon]
  have h₃ : M 3 ≤ C₃ * ε ^ (-(3 / 2) : ℝ) := by
    apply (retained_type_moment_le_areaMoment P x hx _ 3 (by norm_num)).trans
    convert hm₃ using 1; norm_num [ε, denseEpsilon]
  have hxbound : 3 * x ^ 2 / (4 * physicalP ^ 2) ≤ B := by
    dsimp only [B]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx.1 hx.2.le 2) (by norm_num)) (by positivity)
  apply (disjoint_centering_le_moments T MI hg hng x hx.1 hc.2.2 τ δ hτ hδ).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (Real.exp 2 * δ * (physicalP * τ) ^ 3 * B) *
        ((C₂ * ε ^ (-(1 / 2) : ℝ)) * (C₃ * ε ^ (-(3 / 2) : ℝ))) := by
      apply mul_le_mul ?_ (mul_le_mul h₂ h₃ (hM _) (by positivity))
        (mul_nonneg (hM _) (hM _)) (by positivity)
      have he : Real.exp (2 * δ) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
      gcongr
    _ = _ := by
      have hpow : ε ^ (-(1 / 2) : ℝ) * ε ^ (-(3 / 2) : ℝ) = ε ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_add hε]
        norm_num
      dsimp only [ε] at hpow
      rw [show (physicalP * τ) ^ 3 = physicalP ^ 3 * τ ^ 3 by ring]
      change _ = Real.exp 2 * physicalP ^ 3 * B * C₂ * C₃ * δ * τ ^ 3 *
        denseEpsilon g (n g) ^ (-(2 : ℝ))
      rw [← hpow]
      dsimp only [ε]
      ring

theorem actual_disjoint_root_centering_mean_upper (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop, ∀ τ δ : ℝ, 0 ≤ τ → 0 ≤ δ → δ ≤ 1 →
      (∫⁻ X, disjointRootCenteringStatistic T (g := g) (n := n g) τ δ X
        ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (C * δ * τ ^ 3 * (denseEpsilon g (n g)) ^ (-(2 : ℝ))) := by
  obtain ⟨K, hK, h⟩ := actual_disjoint_root_centering_mean_upper_uniform T MI
  exact ⟨K, hK, h n hn⟩

section PairRecognition

open WP.V5.Stage1.PruningRetainedGoodEvent WP.V5.Stage1.RootLeafIsolation

/-- The canonical two-cap star orbit is realized by the actual disjoint
ordered short curves. Their positive cusp labels exclude either nesting
orientation, so both physical edges are incident to the genus root. -/
private theorem disjoint_pair_star_witness (C : CollarGeometry G H T)
    (hg : 1 ≤ g) (X : G.Moduli g n (fun _ => 0)) (high ret : H.Primitive g n X)
    (S₀ S₁ : Finset (Fin n)) (hs₀ : H.planarSide high = some S₀)
    (hs₁ : H.planarSide ret = some S₁) (hdisjoint : Disjoint S₀ S₁)
    (δ : ℝ) (hδ : δ < 2 * Real.arsinh 1) (hℓ₀ : H.length high ≤ δ)
    (hℓ₁ : H.length ret ≤ δ) :
    ∃ o : GeneralPlanarStarOrbit T g n 2 (twoCapTypes S₀.card S₁.card),
      T.orbitMem o.val X ![high, ret] := by
  classical
  let γ : Fin 2 → H.Primitive g n X := ![high, ret]
  let S : Fin 2 → Finset (Fin n) := ![S₀, S₁]
  have hLabels (i : Fin 2) : H.planarSide (γ i) = some (S i) := by
    fin_cases i
    · exact hs₀
    · exact hs₁
  have hStable (i : Fin 2) : 2 ≤ (S i).card := H.planar_stable _ _ (hLabels i)
  have hS (e f : Fin 2) (hef : e ≠ f) : Disjoint (S e) (S f) := by
    fin_cases e <;> fin_cases f
    · exact (hef rfl).elim
    · exact hdisjoint
    · exact hdisjoint.symm
    · exact (hef rfl).elim
  have hne : high ≠ ret := by
    intro he
    rw [he, hs₁] at hs₀
    have hse := Option.some.inj hs₀
    have hS₀ : 0 < S₀.card := by
      have h : 2 ≤ S₀.card := hStable 0
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hS₀
    exact Finset.disjoint_left.mp hdisjoint hc (hse ▸ hc)
  have hi : Function.Injective γ := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [γ]
  have hsimple (i : Fin 2) : H.simple (γ i) := H.planar_simple _ _ (hLabels i)
  have hlen (i : Fin 2) : H.length (γ i) ≤ δ := by
    fin_cases i
    · exact hℓ₀
    · exact hℓ₁
  have hd (i j : Fin 2) (hij : i ≠ j) : T.disjoint (γ i) (γ j) :=
    C.shortSimple_disjoint _ _ (hi.ne hij) (hsimple i) (hsimple j)
      ((hlen i).trans_lt hδ) ((hlen j).trans_lt hδ)
  obtain ⟨o, ho, _⟩ := T.orbit_partition X γ hi hsimple hd
  let D := T.cut o
  have hplanar (e : Fin 2) : D.PlanarSide e (S e) :=
    (T.planarSide_iff o X γ ho hg e (S e)).mp (hLabels e)
  choose U hSide hGen hCusp using hplanar
  have hcuts (e : Fin 2) : ∃ W, D.IsSide e W := ⟨U e, hSide e⟩
  obtain ⟨root, hroot, hzero⟩ := exists_unique_genus_root D hg (T.cut_connected o)
    (T.cut_euler o) (fun e => ⟨U e, hSide e, hGen e⟩)
  have hNoRoot (e : Fin 2) : root ∉ U e :=
    root_not_mem_planar_side D (T.cut_connected o) hcuts root (by omega) e (U e) (hSide e) (hGen e)
  have hNoNest (e : Fin 2) (_ : e ∈ (Finset.univ : Finset (Fin 2)))
      (f : Fin 2) (_ : f ∈ (Finset.univ : Finset (Fin 2))) : ¬ U e ⊂ U f := by
    intro hn
    have hef : e ≠ f := fun he => (ne_of_lt hn) (congrArg U he)
    have hS₀ : 0 < (S e).card := by have := hStable e; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hS₀
    have hc' : c ∈ S f := by
      rw [← hCusp e] at hc
      rw [← hCusp f]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.ssubset_iff_subset_ne.mp hn).1 (Finset.mem_filter.mp hc).2⟩
    exact Finset.disjoint_left.mp (hS e f hef) hc hc'
  have hDisj := disjoint_retained_sides D U Finset.univ hSide root (fun e _ => hNoRoot e) hNoNest
  have hG : highCutGraph D (Finset.univ : Finset (Fin 2)) = ⊥ := by
    ext a b
    simp only [highCutGraph, SimpleGraph.deleteEdges_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨ha, hnot⟩
    obtain ⟨_, e, ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩⟩ := ha
    · exact hnot ⟨e, Finset.mem_univ _, by simp [edgePair, h₀, h₁]⟩
    · exact hnot ⟨e, Finset.mem_univ _, by
        rw [edgePair, h₀, h₁]
        exact Sym2.eq_swap⟩
  have hparent (e : Fin 2) : parentEnd D U e = root := by
    suffices h : (highCutGraph D (Finset.univ : Finset (Fin 2))).Reachable root (parentEnd D U e) by
      rw [hG] at h
      exact (SimpleGraph.reachable_bot.mp h).symm
    apply (highCutGraph_reachable_iff D U Finset.univ (T.cut_connected o) hSide _ _).mpr
    intro j _
    apply iff_of_false (hNoRoot j)
    obtain ⟨hchild, hpar⟩ := child_mem_parent_not D U hSide e
    by_cases hj : j = e
    · subst j
      exact hpar
    · intro hm
      have hc := Finset.disjoint_left.mp (hDisj e (Finset.mem_univ _) j (Finset.mem_univ _) (Ne.symm (show j ≠ e from hj)))
        hchild
      have hsame := side_mem_iff_of_ne D j e (U j) (hSide j) (Ne.symm (show j ≠ e from hj))
      rcases parent_child_endpoints D U e with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
      · rw [h₀, h₁] at hsame
        exact hc (hsame.mp hm)
      · rw [h₀, h₁] at hsame
        exact hc (hsame.mpr hm)
  have hdegree : rootDegree D root = 2 := by
    have hE : rootEdges D root = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro e
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases parent_child_endpoints D U e with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl (h.trans (hparent e))
      · exact Or.inr (h.trans (hparent e))
    simp [rootDegree, hE]
  have hp (e : Fin 2) : ∃ R, D.PlanarSide e R ∧ R.card = twoCapTypes S₀.card S₁.card e :=
    ⟨S e, ⟨U e, hSide e, hGen e, hCusp e⟩, by fin_cases e <;> rfl⟩
  exact ⟨⟨o, exists_generalPlanarStar_iso D hg _ (T.cut_connected o) (T.cut_euler o)
    hp root hroot hzero hdegree⟩, ho⟩

set_option maxHeartbeats 900000 in
/-- Each eligible actual ordered disjoint curve pair injects into the
measurable WP sum and has exactly the root-centering weight of its slot. -/
theorem disjoint_root_centering_weight_sum_le_statistic
    (C : CollarGeometry G H T) (hg : 1 ≤ g)
    (X : G.Moduli g n (fun _ => 0)) (τ δ : ℝ) (hδ : δ < 2 * Real.arsinh 1)
    (s : Finset (H.Primitive g n X × H.Primitive g n X))
    (hEligible : ∀ q ∈ s, ∃ S₀ S₁ : Finset (Fin n),
      H.planarSide q.1 = some S₀ ∧ H.planarSide q.2 = some S₁ ∧ Disjoint S₀ S₁ ∧
      H.length q.1 ≤ δ ∧ H.length q.2 ≤ δ ∧
      H.length q.2 ≤ physicalP * τ * ((S₁.card : ℝ) - 1)) :
    (∑ q ∈ s, ENNReal.ofReal ((((planarPrimitiveCuspType H q.1 : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2) *
      (H.length q.2 / H.length q.1))) ≤ disjointRootCenteringStatistic T τ δ X := by
  classical
  let k (j k : Fin n) : Fin 2 → ℕ := twoCapTypes (j.val + 2) (k.val + 2)
  let Ω := Σ j : Fin n, Σ l : Fin n, Σ o : GeneralPlanarStarOrbit T g n 2 (k j l),
    {γ : Fin 2 → H.Primitive g n X // T.orbitMem o.val X γ}
  let mark (l : Fin n) := highRetainedLengthMark δ
    (min δ (physicalP * τ * (((l.val + 2 : ℕ) : ℝ) - 1)))
  let a (j : Fin n) : ℝ := (((j.val + 2 : ℕ) : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2
  let weight (w : Ω) : ℝ≥0∞ :=
    if w.1.val + 2 + (w.2.1.val + 2) ≤ n then
      ENNReal.ofReal (a w.1) * mark w.2.1 (fun i => H.length (w.2.2.2.val i))
    else 0
  let original (q : H.Primitive g n X × H.Primitive g n X) : ℝ≥0∞ :=
    ENNReal.ofReal ((((planarPrimitiveCuspType H q.1 : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2) *
      (H.length q.2 / H.length q.1))
  have hWitness (q : ↥s) : ∃ w : Ω,
      w.2.2.2.val = (![q.val.1, q.val.2] : Fin 2 → H.Primitive g n X) ∧ weight w = original q.val := by
    obtain ⟨S₀, S₁, hs₀, hs₁, hS, hL₀, hL₁, hτ⟩ := hEligible q.val q.property
    have hbound : S₀.card + S₁.card ≤ n := by
      calc
        _ = (S₀ ∪ S₁).card := (Finset.card_union_of_disjoint hS).symm
        _ ≤ Fintype.card (Fin n) := Finset.card_le_univ _
        _ = n := Fintype.card_fin n
    have hstable₀ := H.planar_stable _ _ hs₀
    have hstable₁ := H.planar_stable _ _ hs₁
    let j : Fin n := ⟨S₀.card - 2, by omega⟩
    let l : Fin n := ⟨S₁.card - 2, by omega⟩
    have hj : j.val + 2 = S₀.card := by dsimp [j]; omega
    have hl : l.val + 2 = S₁.card := by dsimp [l]; omega
    obtain ⟨o, ho⟩ := disjoint_pair_star_witness T C hg X q.val.1 q.val.2 S₀ S₁
      hs₀ hs₁ hS δ hδ hL₀ hL₁
    have hk : k j l = twoCapTypes S₀.card S₁.card := by simp only [k, hj, hl]
    let o' : GeneralPlanarStarOrbit T g n 2 (k j l) :=
      ⟨o.val, by rw [hk]; exact o.property⟩
    refine ⟨⟨j, l, o', ⟨![q.val.1, q.val.2], ho⟩⟩, rfl, ?_⟩
    dsimp only [weight, a, mark, highRetainedLengthMark, original]
    rw [hj, hl, ite_eq_left hbound]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hlen : H.length q.val.1 ∈ Ioc 0 δ ∧
        H.length q.val.2 ∈ Ioc 0 (min δ (physicalP * τ * ((S₁.card : ℝ) - 1))) :=
      ⟨⟨H.length_pos _, hL₀⟩, ⟨H.length_pos _, le_min hL₁ hτ⟩⟩
    rw [ite_eq_left hlen, ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (sq_nonneg _)),
      planarPrimitiveCuspType_of_side H q.val.1 S₀ hs₀]
  choose f hf hValue using hWitness
  have hInjective : Function.Injective f := by
    intro p q hpq
    have h := (hf p).symm.trans ((congrArg (fun w : Ω => w.2.2.2.val) hpq).trans (hf q))
    exact Subtype.ext (Prod.ext (congrFun h 0) (congrFun h 1))
  have hSum : ∑' w : Ω, weight w = disjointRootCenteringStatistic T τ δ X := by
    unfold Ω disjointRootCenteringStatistic
    rw [ENNReal.tsum_sigma', tsum_fintype]
    apply Finset.sum_congr rfl
    intro j _
    rw [ENNReal.tsum_sigma', tsum_fintype]
    apply Finset.sum_congr rfl
    intro l _
    rw [ENNReal.tsum_sigma']
    by_cases hValid : j.val + 2 + (l.val + 2) ≤ n
    · simp only [weight, ite_eq_left hValid]
      simp only [disjointRootCenteringStatisticOfType, generalPlanarStarWindowSum,
        MulticurveTopology.orbitSum, a, mark, k]
      simp_rw [ENNReal.tsum_mul_left]
    · simp [weight, hValid]
  calc
    _ = ∑' q : ↥s, original q.val := by
      rw [tsum_fintype]
      exact (Finset.sum_coe_sort s original).symm
    _ = ∑' q : ↥s, weight (f q) := by simp only [hValue]
    _ ≤ ∑' w : Ω, weight w := ENNReal.tsum_comp_le_tsum_of_injective hInjective weight
    _ = _ := hSum

end PairRecognition

end WP.V5.Stage1.PruningRootCenteringDisjoint
