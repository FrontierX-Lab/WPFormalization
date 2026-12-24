import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapFirstMoment
import Papers.WP.Proof.RandomGeometry.V5Dense.ActualMomentCriticalBounds
import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.CapScoreNesting

/-! The quadratic opening defect of (P.3) has precisely the fourth
area moment and the original overlap scale. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Filter Set
open scoped Topology BigOperators
namespace WP.V5.DenseCapCount
open WP WP.RandomGeometry WP.Analysis WP.V5.DenseGeometry WP.V5.EndpointWaists
open WP.V5.DensePositiveMoments WP.V5.DenseScales WP.V5.DenseShifts

/-- The exact upper bound after replacing each physical waist squared
by its cap-score cutoff squared. The fourth area moment is of the
original scalar weight, and the normalization is (Q/S^4). -/
theorem cap_score_quadratic_opening_budget (P : PsiTheory) {g n : ℕ}
    (hg : 1 ≤ g) (hn : 2 ≤ n) (I : Finset ℕ) (T : ℝ) :
    (∑ j ∈ I, (T^2 * denseCapMarkWeight P (primitiveSaddleX g n) j) *
      capScoreRadius P g n (j+2) T ^ 2) ≤
      T^4 * (denseQ g n * areaMoment P 4 (primitiveSaddleX g n) / denseS P g n ^ 4) := by
  let x := primitiveSaddleX g n
  let Q := denseQ g n
  let S := denseS P g n
  obtain ⟨hx,_,hQ,hM,hS⟩ := dense_parameters_positive P g n hg hn
  have hx' : x ∈ Ico (0 : ℝ) xCritical := ⟨hx.1.le,hx.2⟩
  have hSq : S^2 = Q * areaMoment P 2 x := Real.sq_sqrt (mul_pos hQ hM).le
  let f := fun j : ℕ => Real.rpow ((j:ℝ)+1) 4 * generalPlanarTypeWeight P (j+2) x
  have hF : Summable f := (actual_moment_radius_comparison P 4 (by norm_num)
    2 (by omega) (by norm_num) x hx').1
  have hs : ∑ j ∈ I, f j ≤ areaMoment P 4 x :=
    hF.sum_le_tsum I (fun j _ => mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (general_planar_type_weight_nonneg P _ _ hx'.1))
  let c := T^4*Q/S^4
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (by positivity) hQ.le) (by positivity)
  calc
    _ = ∑ j ∈ I, c * f j := by
      apply Finset.sum_congr rfl
      intro j _
      have he : capScoreRadius P g n (j+2) T = T*((j:ℝ)+1)/S := by
        unfold capScoreRadius
        rw [Nat.cast_add,Nat.cast_ofNat]
        congr 2
        ring
      rw [he]
      change (T^2 * denseCapMarkWeight P x j) * (T*((j:ℝ)+1)/S)^2 = c*f j
      have hf : Real.rpow ((j:ℝ)+1) 4 = ((j:ℝ)+1)^4 := by
        exact Real.rpow_natCast _ 4
      dsimp only [denseCapMarkWeight,c,f]
      rw [hf,div_pow,show S^4=(S^2)^2 by ring,hSq]
      field_simp [hS.ne',hQ.ne',hM.ne']
    _ = c * ∑ j ∈ I, f j := (Finset.mul_sum _ _ _).symm
    _ ≤ c * areaMoment P 4 x := mul_le_mul_of_nonneg_left hs hc
    _ = _ := by dsimp only [c,Q,S,x]; ring

/-- At dense rates the exact fourth moment defect in (P.3) is controlled
by the same eta as the earlier nested-pair error. -/
theorem dense_fourth_opening_budget_le_eta (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop,
      0 ≤ denseQ g (n g)*areaMoment P 4 (primitiveSaddleX g (n g))/denseS P g (n g)^4 ∧
      denseQ g (n g)*areaMoment P 4 (primitiveSaddleX g (n g))/denseS P g (n g)^4 ≤
        C*denseEta g (n g) := by
  obtain ⟨C₄,hC₄,h4⟩ := actual_moment_critical_bound P 4 (by norm_num)
  obtain ⟨B,hB,hnest⟩ := dense_nonstar_prefactor_le_eta_power P n hn 2 1 (by omega)
  let Cq := xCritical/(4*physicalP)+1
  have hCq : 0 < Cq := by
    dsimp [Cq,physicalP]
    positivity [critical_x_pos]
  have hq := (actual_Q_cusp_ratio n hn).eventually_lt_const
    (show xCritical/(4*physicalP)<Cq by dsimp [Cq]; linarith)
  refine ⟨Cq*C₄*B,by positivity,?_⟩
  filter_upwards [(dense_saddle_tendsto_left n hn).eventually h4,hnest,hq,
    eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g h4g hng hqg hg hcusps
  let e := denseEpsilon g (n g)
  let x := primitiveSaddleX g (n g)
  let Q := denseQ g (n g)
  let S := denseS P g (n g)
  let m := (n g : ℝ)
  obtain ⟨hx,he,hQ,_,hS⟩ := dense_parameters_positive P g (n g) hg hcusps
  have hm : 0 < m := by
    change (0:ℝ) < (n g:ℝ)
    exact_mod_cast (show 0 < n g by omega)
  have hqg' : Q ≤ Cq*m := (div_lt_iff₀ hm).mp hqg |>.le
  have hp := actual_moment_nonnegative P 4 x hx.1.le
  change _ ≤ C₄*e^(-(4-3/2:ℝ)) at h4g
  have hbase : m/S^4 * e^(-(4-3/2:ℝ)) ≤ B*denseEta g (n g) := by
    norm_num at hng ⊢
    exact hng
  refine ⟨div_nonneg (mul_nonneg hQ.le hp) (pow_nonneg hS.le _),?_⟩
  change Q*areaMoment P 4 x/S^4 ≤ _
  calc
    _ ≤ (Cq*m)*(C₄*e^(-(4-3/2:ℝ)))/S^4 :=
      div_le_div_of_nonneg_right (mul_le_mul hqg' h4g hp (by positivity)) (by positivity)
    _ = (Cq*C₄)*(m/S^4*e^(-(4-3/2:ℝ))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hbase (by positivity)).trans_eq (by ring)

/-- The exact numerical defect tends to zero in the subcubic regime. -/
theorem subcubic_dense_fourth_opening_budget_zero (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0)) :
    Tendsto (fun g => denseQ g (n g)*areaMoment P 4 (primitiveSaddleX g (n g))/denseS P g (n g)^4)
      atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := dense_fourth_opening_budget_le_eta P n hn
  have ht := (subcubic_denseEta_tendsto_zero P n hn hsub).const_mul C
  rw [mul_zero] at ht
  exact squeeze_zero' (hC.mono fun _ h => h.1) (hC.mono fun _ h => h.2) ht

end WP.V5.DenseCapCount
