import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPrefixGluing.Limits

/-! Current-paper quantitative residual-size consumption. The full actual
side-tree/cemetery prefix measures are unchanged. The initial type is fixed;
the universal constant precedes it and the deterministic depth/threshold. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.RootPrefixDelta
open Common Common.Followup PrefixMassTail GrowingPrefixTV MeasurePrefixTV
open RawRootDecorationTV

theorem actual_all_depths_eventual_cap :
    ∃ C : ℝ, 0 < C ∧ ∀ θ : SpineType, ∀ τ : ℝ, 0 < τ →
      ∀ᶠ N : ℕ in atTop, ∀ _hN : 0 < N, ∀ h : ℕ,
        nativeEventTV θ N h ≤ C*((h : ℝ)/Real.sqrt (N : ℝ))+τ := by
  obtain ⟨C,hC,hbound⟩ := actual_prefix_mass_power_tail_bound
  refine ⟨12*C,by positivity,?_⟩
  intro θ τ hτ
  filter_upwards [eventually_all_depths_tv_le_twice_mass θ τ hτ] with N hNall
  intro hN h
  have hm := hbound h θ N hN (1/2) (by norm_num)
  have hmR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  have hcoef : 2*C+2*C/(1/2 : ℝ)=6*C := by ring
  rw [hcoef, ENNReal.toReal_ofReal (by positivity)] at hmR
  change (prefixMeasure h θ.val).real {p | (1/2 : ℝ)*(N : ℝ)≤(prefixMass h p : ℝ)} ≤
    (6*C)*(h : ℝ)*(N : ℝ)^(-((1 : ℝ)/2)) at hmR
  rw [show (6*C)*(h : ℝ)*(N : ℝ)^(-((1 : ℝ)/2))=
    (6*C)*((h : ℝ)/Real.sqrt (N : ℝ)) by rw [←depth_scale_eq_div_sqrt]; ring] at hmR
  have ht := hNall hN h
  rw [nativeEventTV,ite_eq_left hN,prefixEventTV_eq_old θ N h hN]
  nlinarith

lemma shifted_floor_sqrt_scale (δ : ℝ) (hδ : 0 ≤ δ) (n M : ℕ)
    (hn : 2*M+1 ≤ n) :
    (floorSqrtDepth δ n : ℝ)/Real.sqrt ((n-M : ℕ) : ℝ) ≤ 2*δ := by
  have hm : 0 < n-M := by omega
  have hmp : (0 : ℝ)<(n-M : ℕ) := by exact_mod_cast hm
  have hnm : (n : ℝ) ≤ 4*((n-M : ℕ) : ℝ) := by
    exact_mod_cast (show n≤4*(n-M) by omega)
  have hs : Real.sqrt (n : ℝ)≤2*Real.sqrt ((n-M : ℕ) : ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    nlinarith [Real.sq_sqrt hmp.le]
  have hf : (floorSqrtDepth δ n : ℝ)≤δ*Real.sqrt (n : ℝ) :=
    Nat.floor_le (mul_nonneg hδ (Real.sqrt_nonneg _))
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hmp)).mpr
  calc
    _ ≤ δ*Real.sqrt (n : ℝ) := hf
    _ ≤ δ*(2*Real.sqrt ((n-M : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hs hδ
    _ = _ := by ring

/-- All fixed initial types, including theta0=0. The actual residual child
has NONROOT size n-M; invalid residuals still cost one in the SAME scalar. -/
theorem actual_fixed_mass_delta_eventual_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ θ : SpineType, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ M : ℕ, ∀ τ : ℝ, 0 < τ → ∀ᶠ n : ℕ in atTop,
        residualPrefixCost θ (floorSqrtDepth δ) n M ≤ C*δ+τ := by
  obtain ⟨C,hC,hcap⟩ := actual_all_depths_eventual_cap
  refine ⟨2*C,by positivity,?_⟩
  intro θ δ hδ _hδ1 M τ hτ
  have he := (tendsto_sub_atTop_nat M).eventually (hcap θ τ hτ)
  filter_upwards [he,eventually_ge_atTop (2*M+1)] with n hcapn hn
  have hm : 0 < n-M := by omega
  rw [residualPrefixCost,ite_eq_right (by omega : ¬ n≤M)]
  have hb := hcapn hm (floorSqrtDepth δ n)
  have hs := shifted_floor_sqrt_scale δ hδ.le n M hn
  exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_left hs hC.le])

end WP.V5.Brownian.BC.RootPrefixDelta
