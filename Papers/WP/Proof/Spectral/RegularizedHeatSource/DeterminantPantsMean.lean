import Papers.WP.Proof.Spectral.RegularizedHeatSource.HeatDensityContinuity
import Papers.WP.Proof.Critical.DisjointPants.CriticalLimit
import Papers.WP.Proof.Volumes.AllCuspRatios
import Papers.WP.Proof.Volumes.FixedGenusAdjacentCuspRatio
import Papers.WP.Proof.Analysis.VolumeProfileRegular
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A positive native two-cusp waist mean per cusp at each determinant
density, including the fixed-genus realization of the zero endpoint. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External WP.RandomGeometry
open WP.V5.Critical.DisjointPants
open WP.V5.Stage1.HTStatementAudit WP.Analysis
open scoped _root_.Topology ENNReal

private theorem profileC_upper_on_interval {x R : ℝ} (hx : 0≤x) (hR : x≤R) :
    profileC x ≤ (4*Real.pi^2)*Real.exp R := by
  have hp := volume_profile_C_pos x hx
  have h := volume_profile_C_log_comparison x 0 hx le_rfl
  rw [min_eq_right hx,sub_zero,abs_of_nonneg hx,add_zero,div_one] at h
  have h0 : profileC 0 = 4*Real.pi^2 := by simp [profileC]
  rw [h0] at h
  have he : Real.log (profileC x) ≤ Real.log (4*Real.pi^2)+R := by
    linarith [(le_abs_self _).trans h]
  have hh := Real.exp_le_exp.mpr he
  rwa [Real.exp_log hp,Real.exp_add,Real.exp_log (by positivity : 0<4*Real.pi^2)] at hh

/-- At every finite nonnegative density one genuine WP sequence realizes
a positive adjacent-cusp volume ratio at the paper's normalization. -/
theorem exists_cusp_genus_ratio_sequence_adjacent_volume {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (θ : ℝ) (hθ : 0≤θ) :
    ∃ (gs ns : ℕ → ℕ) (c : ℝ), 0<c ∧ Tendsto ns atTop atTop ∧
      Tendsto (fun i => (gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 θ) ∧
      ∀ᶠ i in atTop, 3≤gs i ∧ c ≤ (ns i:ℝ)*volumeModel P (gs i) (ns i-1)/volumeModel P (gs i) (ns i) := by
  by_cases hZ : θ=0
  · subst θ
    let ns (i : ℕ) := i+4
    have hn : Tendsto ns atTop atTop := tendsto_add_atTop_nat 4
    let L := WP.xCritical/(2*Real.pi^2)
    have hL : 0<L := by dsimp [L]; positivity [xCritical_pos_parameter]
    refine ⟨fun _=>3,ns,L/2,by positivity,hn,?_ ,?_⟩
    · exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
    have ht := (fixed_genus_adjacent_cusp_ratio P G 3).comp (tendsto_add_atTop_nat 3)
    have hv : Tendsto (fun i => (ns i:ℝ)*volumeModel P 3 (ns i-1)/volumeModel P 3 (ns i)) atTop (𝓝 L) := by
      apply ht.congr'
      apply Eventually.of_forall
      intro i
      have h₁ : WP.Stable 3 (i+3) := by unfold WP.Stable; omega
      have h₂ : WP.Stable 3 (i+3+1) := by unfold WP.Stable; omega
      dsimp only [Function.comp_def]
      rw [Geometry.cuspVolume_eq_volumeModel P G _ _ h₁,Geometry.cuspVolume_eq_volumeModel P G _ _ h₂]
      simp only [ns,show i+4-1=i+3 by omega,show i+3+1=i+4 by omega,Nat.cast_add,Nat.cast_ofNat]
      ring
    filter_upwards [hv.eventually (Ici_mem_nhds (show L/2<L by linarith))] with i hi
    exact ⟨le_rfl,hi⟩
  · have hθ0 : 0<θ := lt_of_le_of_ne hθ (Ne.symm hZ)
    obtain ⟨gs,ns,hn,hRate⟩ := exists_cusp_genus_ratio_sequence θ hθ
    have hGenusReal : Tendsto (fun i => (gs i:ℝ)) atTop atTop := by
      have h := (tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop (by positivity : 0<θ/2)
      apply tendsto_atTop_mono' atTop ?_ h
      filter_upwards [hRate.eventually (Ici_mem_nhds (show θ/2<θ by linarith)),hn.eventually_ge_atTop 1]
        with i hi hni
      have hnR : 0 < (ns i:ℝ) := by exact_mod_cast (by omega : 0<ns i)
      exact (le_div_iff₀ hnR).mp hi
    have hg : Tendsto gs atTop atTop := tendsto_natCast_atTop_iff.mp hGenusReal
    have hInv : Tendsto (fun i => (ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 θ⁻¹) := by
      simpa only [inv_div] using hRate.inv₀ hZ
    obtain ⟨K,hK,G₀,hRatio⟩ := volume_ratios_cusp_all_independent P
    let B := (4*Real.pi^2)*Real.exp (θ⁻¹+1)
    let D := 4*(θ+1)*B
    have hD : 0<D := by dsimp [D,B]; positivity
    refine ⟨gs,ns,D⁻¹,by positivity,hn,hRate,?_⟩
    filter_upwards [hg.eventually_ge_atTop 3,hg.eventually_ge_atTop G₀,
      hGenusReal.eventually_ge_atTop K,hn.eventually_ge_atTop 1,
      hRate.eventually_le_const (lt_add_one θ),hInv.eventually_le_const (lt_add_one θ⁻¹)] with i hi hGi hKi hni hUpper hLow
    have hgR : 0<(gs i:ℝ) := by exact_mod_cast (by omega : 0<gs i)
    have hnR : 0<(ns i:ℝ) := by exact_mod_cast (by omega : 0<ns i)
    have hVn := volume_pos P (gs i) (ns i) (by omega)
    have hVp := volume_pos P (gs i) (ns i-1) (by omega)
    let e := ((ns i-1:ℕ):ℝ)/(gs i:ℝ)
    have he0 : 0≤e := by dsimp [e]; positivity
    have heU : e≤θ⁻¹+1 := (div_le_div_of_nonneg_right
      (show ((ns i-1:ℕ):ℝ)≤(ns i:ℝ) by exact_mod_cast Nat.sub_le _ _) hgR.le).trans hLow
    have hC := volume_profile_C_pos e he0
    have hCB : profileC e ≤ B := profileC_upper_on_interval he0 heU
    have hV := hRatio (gs i) hGi (ns i-1)
    rw [Nat.sub_add_cancel hni] at hV
    have hE : volumeModel P (gs i) (ns i)/(2*(gs i:ℝ)*volumeModel P (gs i) (ns i-1))/profileC e ≤ 2 := by
      have hsmall : K/(gs i:ℝ)≤1 := (div_le_iff₀ hgR).mpr (by simpa using hKi)
      change |volumeModel P (gs i) (ns i)/(2*(gs i:ℝ)*volumeModel P (gs i) (ns i-1))/profileC e-1| ≤
        K/(gs i:ℝ) at hV
      linarith [(abs_le.mp hV).2]
    have hVtrue := (div_le_iff₀ (by positivity : 0<2*(gs i:ℝ)*volumeModel P (gs i) (ns i-1))).mp
      ((div_le_iff₀ hC).mp hE)
    have hgB := (div_le_iff₀ hnR).mp hUpper
    have hBound : volumeModel P (gs i) (ns i) ≤ (D*(ns i:ℝ))*volumeModel P (gs i) (ns i-1) := by
      refine hVtrue.trans ?_
      have h' := mul_le_mul (show (gs i:ℝ)≤(θ+1)*(ns i:ℝ) from hgB) hCB hC.le (by positivity)
      have h'' := mul_le_mul_of_nonneg_left h' (show 0≤4*volumeModel P (gs i) (ns i-1) by positivity)
      dsimp [D]
      nlinarith only [h'']
    refine ⟨hi,(le_div_iff₀ hVn).mpr ?_⟩
    rw [inv_mul_le_iff₀ hD]
    simpa only [mul_assoc] using hBound

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (Top : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H Top)

private def determinantPantsWindow : Fin 1 → Set ℝ := fun _ => Ioc (1/8) (1/4)

private theorem determinantPantsWindow_sub (i : Fin 1) : determinantPantsWindow i ⊆ Icc 0 (1/4) := by
  rintro s ⟨ha,hb⟩
  exact ⟨by linarith,hb⟩

include MI in
/-- The small physical two-cusp waist window has a strict linear native
WP mean whenever the adjacent cusp ratio is bounded from below. -/
theorem determinant_pants_window_positive_mean {g n : ℕ} (hg : 3≤g) (hn : 2≤n)
    (c : ℝ) (hc : 0<c) (hV : c≤(n:ℝ)*volumeModel P g (n-1)/volumeModel P g n) :
    ENNReal.ofReal ((c*(3/512))*(n:ℝ)) ≤
      ∫⁻ X : G.Moduli g n (fun _=>0), (windowCount Top X (1/4) determinantPantsWindow : ℝ≥0∞)
        ∂wpProbability G g n := by
  have hI (i : Fin 1) : MeasurableSet (determinantPantsWindow i) := measurableSet_Ioc
  have hw : pantsWindowWeight 1 determinantPantsWindow = 3/128 := by
    rw [pants_window_weight_eq_product,Fin.prod_univ_one]
    change (∫ x in Ioc (1/8:ℝ) (1/4), x)=_
    rw [←intervalIntegral.integral_of_le (by norm_num : (1/8:ℝ)≤1/4),integral_id]
    norm_num
  have hP := (pants_window_volume_bounds P g (n-1) 1 (by omega) (by omega)
    (by omega) determinantPantsWindow hI _ determinantPantsWindow_sub).1
  rw [hw] at hP
  rw [windowCount_probability_lintegral Top MI hg (by simpa using hn) _ _ hI determinantPantsWindow_sub]
  apply ENNReal.ofReal_le_ofReal
  have hVn := volume_pos P g n (by omega)
  have hVn1 := volume_pos P g (n-1) (by omega)
  have hN1 : 0≤((n-1:ℕ):ℝ) := by positivity
  have hnR : (2:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have hF : (n.descFactorial 2:ℝ) = (n:ℝ)*((n:ℝ)-1) := by
    rw [Nat.descFactorial_succ,Nat.descFactorial_one,Nat.cast_mul,Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
    ring
  have hNsub : (n:ℝ)-1 ≥ 0 := by linarith
  norm_num only [pow_one,Nat.mul_one]
  calc
    _ ≤ ((n:ℝ)-1)/2*c*(3/128) := by nlinarith [mul_nonneg (show 0≤(n:ℝ)-2 by linarith) hc.le]
    _ ≤ ((n:ℝ)-1)/2*((n:ℝ)*volumeModel P g (n-1)/volumeModel P g n)*(3/128) := by
      gcongr
    _ = ((n.descFactorial 2:ℝ)/(2*volumeModel P g n))*(volumeModel P g (n-1)*(3/128)) := by
      rw [hF]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)

end WP.V5.Stage1.RegularizedHeat
