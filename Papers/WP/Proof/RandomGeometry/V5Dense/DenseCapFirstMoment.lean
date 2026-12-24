import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapMarkTransform
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseUniformShift
import Papers.WP.Proof.RandomGeometry.V5Dense.DensePhysicalWaist
import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.CapScoreCount

/-! The actual original WP first moment in a bounded growing-mark window. -/

noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.DenseCapCount

open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.DenseShifts WP.V5.DenseScales WP.V5.EndpointWaists
open WP.V5.Stage1.SinglePlanar WP.V5.Stage1.SupercriticalPlanarScore
open scoped Topology

/-- The one-star zero-boundary integral with the original score radius has
exactly its area-biased probability weight times the modeled coefficient shift. -/
theorem cap_first_base_eq_mark_weight (P : PsiTheory) (g n j : ℕ)
    (hg : 2 ≤ g) (hj : j + 2 ≤ n) (t : ℝ) :
    primitivePlanarFirstBase P g n (j + 2) (capScoreRadius P g n (j + 2) t) =
      shiftedRatio P g n (j + 1) * (t ^ 2 * denseCapMarkWeight P (primitiveSaddleX g n) j) := by
  have hN : 2 ≤ n := by omega
  obtain ⟨hx, _, hQ, hM, hS⟩ := dense_parameters_positive P g n (by omega) hN
  have hSsq : denseS P g n ^ 2 = denseQ g n * areaMoment P 2 (primitiveSaddleX g n) :=
    Real.sq_sqrt (mul_pos hQ hM).le
  have hcoef : 0 < realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) := by
    rw [marked_one_realCoeff_volume, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact div_pos (diagonal_volume_pos_nonempty P g n (by omega) (by unfold Stable; omega))
      (by positivity)
  have hshift :
      realCoeff (iteratedDeriv 1 (Phi P g)) (n - (j + 2)) /
        realCoeff (iteratedDeriv 1 (Phi P g)) (n - 1) =
        shiftedRatio P g n (j + 1) * primitiveSaddleX g n ^ (j + 1) := by
    unfold shiftedRatio
    rw [show n - 1 - (j + 1) = n - (j + 2) by omega]
    field_simp [hcoef.ne', hx.1.ne']
  unfold primitivePlanarFirstBase
  rw [primitive_planar_coefficient_identity P g n (j + 2) hg (by omega) hj, hshift,
    capScoreRadius, div_pow, hSsq, denseCapMarkWeight, general_planar_type_weight_add_two]
  simp only [Nat.cast_add, Nat.cast_ofNat, pow_succ, denseQ, primitivePlanarEffectiveScale]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp [hM.ne', hx.1.ne', hn, Real.pi_ne_zero]
  <;> ring

/-- Feasible cusp types in a bounded mark set retain the paper's original
normalized weights. -/
def capScoreMarkMass (P : PsiTheory) (g n : ℕ) (marks : Set ℝ) : ℝ :=
  ∑ j ∈ capScoreMarkIndices g n marks, denseCapMarkWeight P (primitiveSaddleX g n) j

theorem capScoreMarkMass_nonneg_le_one (P : PsiTheory) {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (marks : Set ℝ) : 0 ≤ capScoreMarkMass P g n marks ∧ capScoreMarkMass P g n marks ≤ 1 := by
  have hx := (dense_parameters_positive P g n hg hn).1
  have hx' : primitiveSaddleX g n ∈ Ico (0 : ℝ) xCritical := ⟨hx.1.le, hx.2⟩
  have hnw := denseCapMarkWeight_nonneg P hx'
  unfold capScoreMarkMass
  refine ⟨Finset.sum_nonneg (fun j _ => hnw j), ?_⟩
  have hW := denseCapMarkWeight_hasSum_one P hx'
  rw [← hW.tsum_eq]
  exact hW.summable.sum_le_tsum _ (fun j _ => hnw j)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G) (T : MulticurveTopology.{u, v, w, z} G H)
  (MI : MirzakhaniIntegration G H T)

include T MI in
theorem original_cap_one_mean_between (g n j : ℕ) (hg : 2 ≤ g) (hj : j + 2 ≤ n)
    (t : ℝ) (ht : 0 ≤ t) :
    let L := capScoreRadius P g n (j + 2) t
    let A := ∫ X : G.Moduli g n (fun _ => 0), (H.planarCount X (j + 2) L : ℝ)
      ∂wpProbability G g n
    let w := t ^ 2 * denseCapMarkWeight P (primitiveSaddleX g n) j
    shiftedRatio P g n (j + 1) * w ≤ A ∧
      A ≤ Real.exp L * (shiftedRatio P g n (j + 1) * w) := by
  intro L A w
  have hL : 0 ≤ L := by
    unfold L capScoreRadius
    exact div_nonneg (mul_nonneg ht (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]))
      (dense_parameters_positive P g n (by omega) (by omega)).2.2.2.2.le
  have he := cap_first_base_eq_mark_weight P g n j hg hj t
  constructor
  · change _ ≤ ∫ X : G.Moduli g n (fun _ => 0), (H.planarCount X (j + 2) L : ℝ)
      ∂wpProbability G g n
    rw [single_planar_mean G H T MI hg (j + 2) (by omega)]
    rw [← show primitivePlanarFirstBase P g n (j + 2) L = _ from he,
        ← general_planar_one_star_window_base_eq P g n (j + 2) L hL]
    have hroot : 1 ≤ n - (∑ _i : Fin 1, j + 2) + 1 := by simp
    exact (general_planar_star_window_cut_bounds P g n 1 (fun _ => j + 2) (by omega)
      (by omega) hroot (fun _ => by omega) (fun _ => Icc 0 L) (fun _ => measurableSet_Icc) L
      (fun _ => Subset.rfl)).1
  · exact (actual_planar_all_length_mean_upper H T MI g n hg (by omega) (j + 2)
      (by omega) hj L hL).trans_eq (congrArg (Real.exp L * ·) he)

include T MI in
/-- The actual first-moment discrepancy from the paper's exact cap-mark
weights tends to zero on every bounded mark window, for every fixed score.
The upper cutoff controls the boundary correction uniformly for the moving
cusp types. -/
theorem original_cap_score_first_moment_difference (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (t M : ℝ) (ht : 0 ≤ t) (marks : Set ℝ) (hmarks : marks ⊆ Iic M) :
    Tendsto (fun g =>
      (∫ X : G.Moduli g (n g) (fun _ => 0), (capScoreCount H X t marks : ℝ)
        ∂wpProbability G g (n g)) - t^2 * capScoreMarkMass P g (n g) marks) atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let d := min 1 (η / (4*(1+t^2)))
  have hd : 0 < d := lt_min zero_lt_one (div_pos hη (by positivity))
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hde : d ≤ η / (4*(1+t^2)) := min_le_right _ _
  let Lmax := fun g => t*M/(denseEpsilon g (n g)*denseS P g (n g))
  have hLm : Tendsto Lmax atTop (𝓝 0) := subcubic_physical_waist_zero P n hn hsub t M
  have hExp : Tendsto (fun g => Real.exp (Lmax g)) atTop (𝓝 1) := by
    simpa only [Real.exp_zero, Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp hLm
  have hnear := dense_shifts_uniform P n hn M d hd
  filter_upwards [hnear, (hExp.eventually_lt_const (show 1 < 1+d by linarith)).mono
      (fun _ h => h.le), eventually_ge_atTop (2 : ℕ), (dense_cusps_tendsto n hn).eventually_ge_atTop 2]
      with g hshift hexp hg hng
  let I := capScoreMarkIndices g (n g) marks
  let W := fun j => denseCapMarkWeight P (primitiveSaddleX g (n g)) j
  let A := fun j => ∫ X : G.Moduli g (n g) (fun _ => 0), (H.planarCount X (j+2)
      (capScoreRadius P g (n g) (j+2) t) : ℝ) ∂wpProbability G g (n g)
  have hx := dense_parameters_positive P g (n g) (by omega) hng
  have hW (j : ℕ) : 0 ≤ W j := denseCapMarkWeight_nonneg P ⟨hx.1.1.le, hx.1.2⟩ j
  have hbound (j : ℕ) (hj : j ∈ I) :
      (1-d) * (t^2 * W j) ≤ A j ∧ A j ≤ (1+d)^2 * (t^2 * W j) := by
    have hjmax : j + 2 ≤ n g := by
      have h := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      omega
    have hmark : denseEpsilon g (n g) * ((j : ℝ)+1) ≤ M := by
      have h := hmarks (Finset.mem_filter.mp hj).2
      simpa only [Set.mem_Iic, capMark, Nat.cast_add, Nat.cast_ofNat,
        show (2 : ℝ)-1=1 by norm_num, add_sub_assoc] using h
    have hwindow : ((j+1 : ℕ) : ℝ) ≤ M / denseEpsilon g (n g) := by
      push_cast
      exact (le_div_iff₀ hx.2.1).mpr (by simpa only [mul_comm] using hmark)
    have hco := abs_le.mp (hshift (j+1) hwindow)
    have hL : capScoreRadius P g (n g) (j+2) t ≤ Lmax g := by
      have hmark' := (le_div_iff₀ hx.2.1).mpr (by simpa only [mul_comm] using hmark)
      unfold capScoreRadius Lmax
      rw [Nat.cast_add, Nat.cast_ofNat, add_sub_assoc, show (2 : ℝ)-1=1 by norm_num]
      calc
        _ ≤ t * (M / denseEpsilon g (n g)) / denseS P g (n g) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmark' ht) hx.2.2.2.2.le
        _ = _ := by ring
    obtain ⟨hl, hu⟩ := original_cap_one_mean_between H T MI g (n g) j hg hjmax t ht
    have hw : 0 ≤ t^2 * W j := mul_nonneg (sq_nonneg _) (hW _)
    refine ⟨(mul_le_mul_of_nonneg_right (by linarith [hco.1]) hw).trans hl, hu.trans ?_⟩
    have hExp' := (Real.exp_le_exp.mpr hL).trans hexp
    have hUp : shiftedRatio P g (n g) (j+1) ≤ 1+d := by linarith [hco.2]
    calc
      _ ≤ Real.exp (capScoreRadius P g (n g) (j+2) t) * ((1+d) * (t^2*W j)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hUp hw) (Real.exp_pos _).le
      _ ≤ (1+d) * ((1+d) * (t^2*W j)) :=
        mul_le_mul_of_nonneg_right hExp' (mul_nonneg (by linarith) hw)
      _ = _ := by ring
  have hlow := Finset.sum_le_sum (fun j hj => (hbound j hj).1)
  have hupp := Finset.sum_le_sum (fun j hj => (hbound j hj).2)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hlow hupp
  have hInt : (∫ X : G.Moduli g (n g) (fun _ => 0), (capScoreCount H X t marks : ℝ)
      ∂wpProbability G g (n g)) = ∑ j ∈ I, A j := by
    simp only [capScoreCount, Nat.cast_sum, I]
    exact integral_finsetSum _ (fun j _ => single_planar_integrable G T MI hg (j+2) _)
  have hMass := capScoreMarkMass_nonneg_le_one P (g:=g) (n:=n g) (by omega) hng marks
  let c := t^2 * capScoreMarkMass P g (n g) marks
  have hc : 0 ≤ c := mul_nonneg (sq_nonneg _) hMass.1
  have hc' : c ≤ t^2 := mul_le_of_le_one_right (sq_nonneg _) hMass.2
  have hη' : 3*d*t^2 < η := by
    have hD := (le_div_iff₀ (show 0 < 4*(1+t^2) by positivity)).mp hde
    nlinarith [mul_nonneg hd.le (sq_nonneg t)]
  change dist ((∫ X : G.Moduli g (n g) (fun _ => 0), (capScoreCount H X t marks : ℝ)
    ∂wpProbability G g (n g))-c) 0 < η
  rw [Real.dist_eq, sub_zero, hInt, abs_lt]
  change (1-d)*c ≤ ∑ j ∈ I, A j at hlow
  change (∑ j ∈ I, A j) ≤ (1+d)^2*c at hupp
  have hstep₁ : d*c ≤ 3*d*t^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hc' hd.le]
  have hstep₂ : ((1+d)^2-1)*c ≤ 3*d*t^2 := by
    have hk : (1+d)^2-1 ≤ 3*d := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd₁)]
    exact (mul_le_mul_of_nonneg_right hk hc).trans (mul_le_mul_of_nonneg_left hc' (by positivity))
  constructor <;> linarith

end WP.V5.DenseCapCount
