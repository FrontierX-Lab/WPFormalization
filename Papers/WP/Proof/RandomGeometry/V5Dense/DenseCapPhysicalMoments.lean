import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapDisjointMoments

/-! Relative one-cap and ordered disjoint cap moments at a common moving
physical waist cutoff, including the crossover in (P.4). -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators

namespace WP.V5.DenseCapCount
open WP WP.External WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts
open WP.V5.EndpointWaists WP.V5.DenseScales
universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- The exact physical length test and actual ordered disjoint WP moment
have relative error o(1), uniformly over all bounded multiples of the
crossover cusp scale. The result applies when the expected count diverges. -/
theorem original_ordered_disjoint_cap_physical_moment_relative
    (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (L : ℕ → ℝ) (hL : Tendsto L atTop (𝓝 0))
    (hL₀ : ∀ᶠ g in atTop, 0 ≤ L g) (r : ℕ) (C e : ℝ) (he : 0 < e) (he₁ : e ≤ 1) :
    ∀ᶠ g in atTop, ∀ j : Fin (r+1) → ℕ,
      ((∑ i, (j i+2) : ℕ):ℝ) ≤ C/denseEpsilon g (n g) →
      let J := fun _ : Fin (r+1) => Ioc 0 (L g)
      let F := (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
        generalPlanarStarWindowSum T g (n g) (r+1) (fun i => j i+2) (pantsWindowTest J) X
          ∂wpProbability G g (n g)).toReal
      let M := ∏ i, (denseQ g (n g)*L g^2) *
        generalPlanarTypeWeight P (j i+2) (primitiveSaddleX g (n g))
      (1-e)*M ≤ F ∧ F ≤ (1+e)^2*M := by
  have hexp : Tendsto (fun g => Real.exp (((r+1:ℕ):ℝ)*L g)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,mul_zero,Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp (hL.const_mul ((r+1:ℕ):ℝ))
  filter_upwards [dense_window_data n hn C,eventually_ge_atTop (2:ℕ),hL₀,
    dense_cap_star_prefactor_uniform P n hn r C e he,
    hexp.eventually_lt_const (show 1<1+e by linarith)] with g hWindow hg hLg hPref hExp
  intro j hj
  dsimp only
  let k := fun i => j i+2
  let K := ∑ i,k i
  let J := fun _ : Fin (r+1) => Ioc 0 (L g)
  let s := fun _ : Fin (r+1) => (0:ℝ)
  let τ := fun i : Fin (r+1) => L g*denseS P g (n g)/((j i:ℝ)+1)
  obtain ⟨hg₁,hn₂,_,_,hShift⟩ := hWindow
  have hp := dense_parameters_positive P g (n g) hg₁ hn₂
  have hS := hp.2.2.2.2
  have hx := hp.1
  have hQ := hp.2.2.1
  have hM := hp.2.2.2.1
  have hk (i) : 2 ≤ k i := by dsimp [k]; omega
  have hKn : K ≤ n g := (hShift K hj).trans (Nat.sub_le _ _)
  have hKr : r+1 ≤ K := by
    calc
      _ = ∑ _i : Fin (r+1), (1:ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => by have := hk i; omega)
  have hroot : 1 ≤ n g-K+(r+1) := by omega
  have hτ (i) : s i ≤ τ i := by dsimp [s,τ]; positivity
  have hJ : capStarScoreWindow P g (n g) (r+1) j s τ = J := by
    funext i
    have h1 : 0 < (j i:ℝ)+1 := by positivity
    have heq : capScoreRadius P g (n g) (j i+2) (τ i)=L g := by
      dsimp only [capScoreRadius,τ]
      push_cast
      field_simp [h1.ne',hS.ne']
      ring
    have hzero : capScoreRadius P g (n g) (j i+2) (s i) = 0 := by simp [capScoreRadius,s]
    simp only [capStarScoreWindow, J, heq, hzero]
  have hSsq : denseS P g (n g)^2 =
      denseQ g (n g)*areaMoment P 2 (primitiveSaddleX g (n g)) :=
    Real.sq_sqrt (mul_pos hQ hM).le
  have hWeight (i) : (τ i^2-s i^2)*denseCapMarkWeight P (primitiveSaddleX g (n g)) (j i) =
      (denseQ g (n g)*L g^2)*generalPlanarTypeWeight P (k i) (primitiveSaddleX g (n g)) := by
    have h1 : 0 < (j i:ℝ)+1 := by positivity
    simp only [s,zero_pow (by decide : (2:ℕ)≠0),sub_zero,τ,div_pow,mul_pow,hSsq,denseCapMarkWeight]
    field_simp [h1.ne',hM.ne']
    ring
  let F := denseCapLabelFactor (n g) K r*shiftedRatio P g (n g) (K-(r+1))
  let M := ∏ i, (denseQ g (n g)*L g^2)*
    generalPlanarTypeWeight P (k i) (primitiveSaddleX g (n g))
  have hbase := cap_star_score_base_eq P g (n g) r j hg hKn s τ hτ
  dsimp only at hbase
  rw [hJ] at hbase
  simp_rw [hWeight] at hbase
  change generalPlanarStarWindowBase P g (n g) (r+1) k J = F*M at hbase
  have hmeas (i) : MeasurableSet (J i) := measurableSet_Ioc
  have hNonneg (i) : J i ⊆ Icc 0 (L g) := Ioc_subset_Icc_self
  have hz := generalPlanarStar_windows_moment_toReal G H T MI (g := g) (n := n g) k hg hk (by
    intro h
    have eq := congrArg Prod.snd h
    simp only at eq
    omega) J hmeas (fun i a ha => (hNonneg i ha).1)
  have hb := general_planar_star_window_cut_bounds P g (n g) (r+1) k hg₁ (by omega)
    hroot hk J hmeas (L g) hNonneg
  have hB := (cap_star_boundary_correction_le P G (r+1) k hk (L g) hLg).trans hExp.le
  have hF := abs_le.mp (hPref K hKr hKn hj)
  have hF₁ : 1-e ≤ F := by dsimp only [F]; linarith [hF.1]
  have hF₂ : F ≤ 1+e := by dsimp only [F]; linarith [hF.2]
  have hM₀ : 0 ≤ M :=
    Finset.prod_nonneg (fun i _ => mul_nonneg (mul_nonneg hQ.le (sq_nonneg _))
      (general_planar_type_weight_nonneg P _ _ hx.1.le))
  rw [hbase] at hb
  change (1-e)*M ≤ _ ∧ _ ≤ (1+e)^2*M
  rw [hz]
  refine ⟨(mul_le_mul_of_nonneg_right hF₁ hM₀).trans hb.1,hb.2.trans ?_⟩
  calc
    _ ≤ (1+e)*(F*M) := mul_le_mul_of_nonneg_right hB
      (mul_nonneg ((sub_nonneg.mpr he₁).trans hF₁) hM₀)
    _ ≤ (1+e)*((1+e)*M) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hF₂ hM₀) (by positivity)
    _ = _ := by ring


/-- The actual band sum has the same relative error. In particular its
first moment and disjoint second factorial contribution factor through the
same finite physical-band intensity, even when it is unbounded. -/
theorem original_cap_band_disjoint_physical_moment_relative
    (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (L : ℕ → ℝ) (hL : Tendsto L atTop (𝓝 0))
    (hL₀ : ∀ᶠ g in atTop, 0 ≤ L g) (r : ℕ) (C e : ℝ) (he : 0 < e) (he₁ : e ≤ 1)
    (Band : ℕ → Finset ℕ)
    (hBand : ∀ᶠ g in atTop, ∀ j : Fin (r+1) → ↥(Band g),
      ((∑ i, ((j i).val+2) : ℕ):ℝ) ≤ C/denseEpsilon g (n g)) :
    ∀ᶠ g in atTop,
      let J := fun _ : Fin (r+1) => Ioc 0 (L g)
      let F := ∑ j : Fin (r+1) → ↥(Band g), (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
        generalPlanarStarWindowSum T g (n g) (r+1) (fun i => (j i).val+2)
          (pantsWindowTest J) X ∂wpProbability G g (n g)).toReal
      let M := ∑ j ∈ Band g, denseQ g (n g)*L g^2*
        generalPlanarTypeWeight P (j+2) (primitiveSaddleX g (n g))
      (1-e)*M^(r+1) ≤ F ∧ F ≤ (1+e)^2*M^(r+1) := by
  have hf := original_ordered_disjoint_cap_physical_moment_relative T MI n hn L hL hL₀ r C e he he₁
  filter_upwards [hf,hBand] with g hfg hBandG
  dsimp only
  let v := fun j : ↥(Band g) => denseQ g (n g)*L g^2*
    generalPlanarTypeWeight P (j.val+2) (primitiveSaddleX g (n g))
  let F := fun j : Fin (r+1) → ↥(Band g) => (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
    generalPlanarStarWindowSum T g (n g) (r+1) (fun i => (j i).val+2)
      (pantsWindowTest (fun _ => Ioc 0 (L g))) X ∂wpProbability G g (n g)).toReal
  have hEach (j : Fin (r+1) → ↥(Band g)) :
      (1-e)*(∏ i, v (j i)) ≤ F j ∧ F j ≤ (1+e)^2*(∏ i, v (j i)) :=
    hfg (fun i => (j i).val) (hBandG j)
  have hPow : (∑ j : Fin (r+1) → ↥(Band g), ∏ i, v (j i)) =
      (∑ j ∈ Band g, denseQ g (n g)*L g^2*
        generalPlanarTypeWeight P (j+2) (primitiveSaddleX g (n g)))^(r+1) := by
    rw [← Fintype.prod_sum (fun (_ : Fin (r+1)) j => v j)]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    congr 1
    exact Finset.sum_coe_sort (Band g) (fun j : ℕ => denseQ g (n g)*L g^2*
      generalPlanarTypeWeight P (j+2) (primitiveSaddleX g (n g)))
  change _ ≤ ∑ j, F j ∧ (∑ j,F j) ≤ _
  rw [← hPow,Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun j _ => (hEach j).1),Finset.sum_le_sum (fun j _ => (hEach j).2)⟩


/-- Smaller caps at the cubic crossover of (P.4), indexed by k−2. -/
def crossoverCapBand (g : ℕ) : Finset ℕ :=
  let k₀ := ⌊(g:ℝ)^2 * Real.rpow (Real.log (g:ℝ)) (-4/5)⌋₊
  (Finset.range (2*k₀+1)).filter (fun j => k₀ ≤ j+2 ∧ j+2 ≤ 2*k₀)

def crossoverCapLength (g : ℕ) : ℝ := Real.rpow (Real.log (g:ℝ)) (-1/2)

/-- Literal (P.4) crossover length and cusp band. The one-cap and ordered
disjoint-pair moments use the very same moving finite intensity. -/
theorem original_crossover_caps_physical_moments_relative
    (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (c : ℝ) (hc : 0 < c)
    (hCubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (r : ℕ) (e : ℝ) (he : 0 < e) (he₁ : e ≤ 1) :
    ∀ᶠ g in atTop,
      let J := fun _ : Fin (r+1) => Ioc 0 (crossoverCapLength g)
      let F := ∑ j : Fin (r+1) → ↥(crossoverCapBand g), (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
        generalPlanarStarWindowSum T g (n g) (r+1) (fun i => (j i).val+2)
          (pantsWindowTest J) X ∂wpProbability G g (n g)).toReal
      let M := ∑ j ∈ crossoverCapBand g, denseQ g (n g)*(crossoverCapLength g)^2*
        generalPlanarTypeWeight P (j+2) (primitiveSaddleX g (n g))
      (1-e)*M^(r+1) ≤ F ∧ F ≤ (1+e)^2*M^(r+1) := by
  have hCast : Tendsto (fun g : ℕ => (g:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog : Tendsto (fun g : ℕ => Real.log (g:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hCast
  have hL := (Real.tendsto_sqrt_atTop.comp hLog).inv_tendsto_atTop
  have hL' : Tendsto crossoverCapLength atTop (𝓝 0) := by
    apply hL.congr'
    filter_upwards [hLog.eventually_ge_atTop 1] with g hLg
    change (Real.sqrt (Real.log (g:ℝ)))⁻¹ = (Real.log (g:ℝ))^(-1/2:ℝ)
    rw [Real.sqrt_eq_rpow,show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg (zero_le_one.trans hLg)]
  have hL₀ : ∀ᶠ g in atTop, 0 ≤ crossoverCapLength g := by
    filter_upwards [hLog.eventually_ge_atTop 1] with g hLg
    exact Real.rpow_nonneg (zero_le_one.trans hLg) _
  let D := (5/2:ℝ)/c+1
  have hD : 0 < D := by dsimp only [D]; positivity
  have hε := (actual_epsilon_cusp_genus_ratio n hn).div hCubic hc.ne'
  have hε' : Tendsto (fun g => denseEpsilon g (n g)*(g:ℝ)^2)
      atTop (𝓝 ((5/2:ℝ)/c)) := by
    apply hε.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
      with g hg hng
    have hgR : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
    have hnR : (0:ℝ)<n g := by exact_mod_cast (show 0<n g by omega)
    simp only [Pi.div_apply]
    field_simp [hgR.ne',hnR.ne']
  apply original_cap_band_disjoint_physical_moment_relative T MI n hn _ hL' hL₀ r
    (2*((r+1:ℕ):ℝ)*D) e he he₁ crossoverCapBand
  filter_upwards [hε'.eventually_lt_const (show (5/2:ℝ)/c<D by dsimp [D]; linarith),
    hLog.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ),
    (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hEg hLg hg hng
  intro j
  let k₀ := ⌊(g:ℝ)^2 * Real.rpow (Real.log (g:ℝ)) (-4/5)⌋₊
  have hG : (k₀:ℝ) ≤ (g:ℝ)^2 := by
    have hPower : Real.rpow (Real.log (g:ℝ)) (-4/5) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hLg (by norm_num)
    have hfloor := Nat.floor_le (show 0 ≤ (g:ℝ)^2 * Real.rpow (Real.log (g:ℝ)) (-4/5)
      from mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hLg) _))
    exact hfloor.trans ((mul_le_mul_of_nonneg_left hPower (sq_nonneg _)).trans_eq (mul_one _))
  have hk (i : Fin (r+1)) : ((j i).val+2:ℕ) ≤ 2*k₀ := (Finset.mem_filter.mp (j i).property).2.2
  have hSum : ((∑ i, ((j i).val+2) : ℕ):ℝ) ≤ ((r+1:ℕ):ℝ)*(2*(g:ℝ)^2) := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _i : Fin (r+1), 2*(g:ℝ)^2 := by
        apply Finset.sum_le_sum
        intro i _
        have h : (((j i).val+2:ℕ):ℝ) ≤ 2*(k₀:ℝ) := by exact_mod_cast hk i
        exact h.trans (mul_le_mul_of_nonneg_left hG (by norm_num))
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have heps := (dense_parameters_positive P g (n g) hg hng).2.1
  apply (le_div_iff₀ heps).mpr
  have h₁ := mul_le_mul_of_nonneg_right hSum heps.le
  have h₂ := mul_le_mul_of_nonneg_left hEg.le (by positivity : 0 ≤ 2*((r+1:ℕ):ℝ))
  nlinarith only [h₁,h₂]

end WP.V5.DenseCapCount
