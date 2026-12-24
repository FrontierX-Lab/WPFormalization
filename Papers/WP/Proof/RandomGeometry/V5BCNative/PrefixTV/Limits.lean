import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixTV.TVBound

/-! Bounded source-only replay of already frozen actual tree proofs.
The canonical complete-side-tree source and normalizations are now genuinely
proved. Historical comments calling them ordinary inputs do not describe
the current mathematical closure; no such result is assumed here. -/


/-! Exact real-threshold version of the original total side-tree mass tail,
including small positive thresholds and zero prefix depth. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.GrowingPrefixTV
open Common Common.Followup PrefixMassTail

theorem actual_prefix_mass_real_tail_bound : ∃ C : ℝ,0<C ∧
    ∀ θ : SpineType,∀ h : ℕ,∀ x : ℝ,0<x →
      prefixMeasure h θ.val {p | x≤(prefixMass h p:ℝ)}≤ENNReal.ofReal (C*(h:ℝ)*x^(-((1:ℝ)/2))) := by
  obtain ⟨C,hC,hbound⟩ := actual_prefix_mass_power_tail_bound
  let D : ℝ := max 1 (6*C)
  have hD1 : 1≤D := le_max_left _ _
  have hDC : 6*C≤D := le_max_right _ _
  have hD : 0<D := lt_of_lt_of_le (by norm_num) hD1
  refine ⟨D,hD,?_⟩
  intro θ h x hx
  by_cases hx1 : 1≤x
  · let N : ℕ := ⌈x⌉₊
    have hN : 0 < N := Nat.ceil_pos.mpr hx
    have hNR : (0:ℝ)<N := by exact_mod_cast hN
    have hceil : (N:ℝ)<x+1 := Nat.ceil_lt_add_one hx.le
    have hxN : x≤(N:ℝ) := Nat.le_ceil x
    have hε : 0<x/(N:ℝ) := div_pos hx hNR
    have hεlow : (1/2:ℝ)≤x/(N:ℝ) := (le_div_iff₀ hNR).mpr (by linarith)
    have hc : 2*C+2*C/(x/(N:ℝ))≤6*C := by
      have hh : 2*C/(x/(N:ℝ))≤4*C := (div_le_iff₀ hε).mpr (by nlinarith [mul_le_mul_of_nonneg_left hεlow hC.le])
      linarith
    have hp := Real.rpow_le_rpow_of_nonpos hx hxN (by norm_num : -((1:ℝ)/2)≤0)
    have hR : (2*C+2*C/(x/(N:ℝ)))*(h:ℝ)*(N:ℝ)^(-((1:ℝ)/2))≤D*(h:ℝ)*x^(-((1:ℝ)/2)) := by
      calc
        _ ≤ (6*C)*(h:ℝ)*x^(-((1:ℝ)/2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)) hp
            (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hDC (Nat.cast_nonneg h)) (Real.rpow_nonneg hx.le _)
    have hh := hbound h θ N hN (x/(N:ℝ)) hε
    rw [div_mul_cancel₀ x hNR.ne'] at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal hR)
  · by_cases hh : h=0
    · subst h
      have he : {p : PrefixData 0 | x≤(prefixMass 0 p:ℝ)}=∅ := by
        ext p
        simp [prefixMass,not_le_of_gt hx]
      rw [he,measure_empty]
      exact zero_le
    · let := prefix_probability θ h
      have hhR : (1:ℝ)≤h := by exact_mod_cast (show 1≤h by omega)
      have hp : 1≤x^(-((1:ℝ)/2)) := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hx
          (le_of_lt (lt_of_not_ge hx1)) (by norm_num : -((1:ℝ)/2)≤0)
      have hprod : 1≤D*(h:ℝ)*x^(-((1:ℝ)/2)) := by
        calc
          1 = 1*1 := by ring
          _ ≤ D*(h:ℝ) := mul_le_mul hD1 hhR (by norm_num) hD.le
          _ = D*(h:ℝ)*1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
      exact prob_le_one.trans (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hprod)

theorem actual_prefix_mass_strict_tail_bound : ∃ C : ℝ,0<C ∧
    ∀ θ : SpineType,∀ h : ℕ,∀ x : ℝ,0<x →
      prefixMeasure h θ.val {p | x<(prefixMass h p:ℝ)}≤ENNReal.ofReal (C*(h:ℝ)/Real.sqrt x) := by
  obtain ⟨C,hC,hbound⟩ := actual_prefix_mass_real_tail_bound
  refine ⟨C,hC,?_⟩
  intro θ h x hx
  have hb := hbound θ h x hx
  rw [Real.rpow_neg hx.le,←Real.sqrt_eq_rpow,←div_eq_mul_inv] at hb
  have hs : {p : PrefixData h | x<(prefixMass h p:ℝ)}⊆{p | x≤(prefixMass h p:ℝ)} :=
    fun p hp => show x≤(prefixMass h p:ℝ) from le_of_lt hp
  exact (measure_mono hs).trans hb

end WP.V5.Brownian.BC.GrowingPrefixTV


/-! The actual full live/cemetery prefix TV tends to zero at every
h_N=o(sqrt N), for each fixed original initial type. Positive sizes are
indexed by N+1 solely to avoid assigning a probability model at size zero. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.GrowingPrefixTV
open Common Common.Followup GrowingPrefixRN PrefixMassTail

def positiveSizeTV (θ : SpineType) (h : ℕ→ℕ) (n : ℕ) : ℝ :=
  prefixTV θ (n+1) (by omega) (h (n+1))

theorem prefix_mass_real_vanishes (θ : SpineType) (h : ℕ→ℕ)
    (hh : Tendsto (fun N : ℕ => (h N:ℝ)*(N:ℝ)^(-((1:ℝ)/2))) atTop (𝓝 0)) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N : ℕ => (prefixMeasure (h N) θ.val).real
      {p | ε*(N:ℝ)≤(prefixMass (h N) p:ℝ)}) atTop (𝓝 0) := by
  have ht := actual_growing_prefix_mass_vanishes h (fun _ => θ) hh ε hε
  have hf (N : ℕ) : prefixMeasure (h N) θ.val {p | ε*(N:ℝ)≤(prefixMass (h N) p:ℝ)}≠⊤ := by
    let := prefix_probability θ (h N)
    exact measure_ne_top _ _
  simpa only [measureReal_def] using (ENNReal.tendsto_toReal_zero_iff hf).mpr ht

theorem positiveSizeTV_nonneg (θ : SpineType) (h : ℕ→ℕ) (n : ℕ) : 0≤positiveSizeTV θ h n :=
  (prefixTV_bounds_common θ (n+1) (by omega) (h (n+1))).1

theorem positiveSizeTV_le_one (θ : SpineType) (h : ℕ→ℕ) (n : ℕ) : positiveSizeTV θ h n≤1 := by
  have hb := (prefixTV_bounds_common θ (n+1) (by omega) (h (n+1))).2
  exact hb.trans (sub_le_self _ ENNReal.toReal_nonneg)

theorem growing_prefix_TV_tendsto_zero (θ : SpineType) (h : ℕ→ℕ)
    (hh : Tendsto (fun N : ℕ => (h N:ℝ)*(N:ℝ)^(-((1:ℝ)/2))) atTop (𝓝 0)) :
    Tendsto (positiveSizeTV θ h) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hTV := eventually_all_depths_tv_le_twice_mass θ (ε/2) (by positivity)
  have hM := (Metric.tendsto_nhds.mp (prefix_mass_real_vanishes θ h hh (1/2) (by norm_num))) (ε/4) (by positivity)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hTV,(tendsto_add_atTop_nat 1).eventually hM] with n hn hm
  have hbound := hn (by omega : 0<n+1) (h (n+1))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (positiveSizeTV_nonneg θ h n)]
  have hmass : (prefixMeasure (h (n+1)) θ.val).real
      {p | (1/2:ℝ)*((n+1:ℕ):ℝ)≤(prefixMass (h (n+1)) p:ℝ)}<ε/4 := by
    rw [Real.dist_eq,sub_zero] at hm
    exact (le_abs_self _).trans_lt hm
  change prefixTV θ (n+1) (by omega) (h (n+1))<ε
  linarith

end WP.V5.Brownian.BC.GrowingPrefixTV


/-! The original δ sqrt N limsup main clause, not merely its sub-square-root
consequence. The single displayed constant comes from the same uniform actual
side-size envelope; the initial type remains fixed before taking the limit. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.GrowingPrefixTV
open Common Common.Followup GrowingPrefixRN PrefixMassTail

def floorSqrtDepth (δ : ℝ) (N : ℕ) : ℕ := ⌊δ*Real.sqrt (N:ℝ)⌋₊

theorem floorSqrtDepth_scaled_le (δ : ℝ) (hδ : 0≤δ) (N : ℕ) (hN : 0 < N) :
    (floorSqrtDepth δ N:ℝ)*(N:ℝ)^(-((1:ℝ)/2))≤δ := by
  have hNR : (0:ℝ)<N := by exact_mod_cast hN
  have hf : (floorSqrtDepth δ N:ℝ)≤δ*Real.sqrt (N:ℝ) := Nat.floor_le (mul_nonneg hδ (Real.sqrt_nonneg _))
  have hp : Real.sqrt (N:ℝ)*(N:ℝ)^(-((1:ℝ)/2))=1 := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hNR]
    norm_num
  calc
    _ ≤ (δ*Real.sqrt (N:ℝ))*(N:ℝ)^(-((1:ℝ)/2)) :=
      mul_le_mul_of_nonneg_right hf (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = δ := by rw [mul_assoc,hp,mul_one]

theorem floorSqrtDepth_mass_real_bound : ∃ C : ℝ,0<C ∧
    ∀ θ : SpineType,∀ δ : ℝ,0≤δ → ∀ N : ℕ,0 < N →
      (prefixMeasure (floorSqrtDepth δ N) θ.val).real
        {p | (1/2:ℝ)*(N:ℝ)≤(prefixMass (floorSqrtDepth δ N) p:ℝ)}≤6*C*δ := by
  obtain ⟨C,hC,hbound⟩ := actual_prefix_mass_power_tail_bound
  refine ⟨C,hC,?_⟩
  intro θ δ hδ N hN
  have hraw := hbound (floorSqrtDepth δ N) θ N hN (1/2) (by norm_num)
  have hscale := floorSqrtDepth_scaled_le δ hδ N hN
  have hR : (2*C+2*C/(1/2:ℝ))*(floorSqrtDepth δ N:ℝ)*(N:ℝ)^(-((1:ℝ)/2))≤6*C*δ := by
    calc
      _ = (6*C)*((floorSqrtDepth δ N:ℝ)*(N:ℝ)^(-((1:ℝ)/2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
  have hENN := hraw.trans (ENNReal.ofReal_le_ofReal hR)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
  simpa only [measureReal_def,ENNReal.toReal_ofReal (show 0≤6*C*δ by positivity)] using hreal

theorem delta_sqrt_eventual_tv_bound : ∃ C : ℝ,0<C ∧
    ∀ θ : SpineType,∀ δ : ℝ,0<δ → δ≤1 → ∀ τ : ℝ,0<τ →
      ∀ᶠ n : ℕ in atTop,positiveSizeTV θ (floorSqrtDepth δ) n≤C*δ+τ := by
  obtain ⟨C,hC,hMass⟩ := floorSqrtDepth_mass_real_bound
  refine ⟨12*C,by positivity,?_⟩
  intro θ δ hδ _hδ1 τ hτ
  have hTV := eventually_all_depths_tv_le_twice_mass θ τ hτ
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hTV] with n hn
  have ht := hn (by omega : 0<n+1) (floorSqrtDepth δ (n+1))
  have hm := hMass θ δ hδ.le (n+1) (by omega)
  change prefixTV θ (n+1) (by omega) (floorSqrtDepth δ (n+1))≤(12*C)*δ+τ
  nlinarith


theorem growing_prefix_delta_limsup : ∃ C : ℝ,0<C ∧
    ∀ θ : SpineType,∀ δ : ℝ,0<δ → δ≤1 →
      Filter.limsup (positiveSizeTV θ (floorSqrtDepth δ)) atTop≤C*δ := by
  obtain ⟨C,hC,hbound⟩ := delta_sqrt_eventual_tv_bound
  refine ⟨C,hC,?_⟩
  intro θ δ hδ hδ1
  apply le_of_forall_pos_le_add
  intro τ hτ
  exact Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le atTop (positiveSizeTV_nonneg θ (floorSqrtDepth δ)))
    (hbound θ δ hδ hδ1 τ hτ)


theorem growing_prefix_comparison :
    (∃ C : ℝ,0<C ∧ ∀ θ : SpineType,∀ δ : ℝ,0<δ → δ≤1 →
      Filter.limsup (positiveSizeTV θ (floorSqrtDepth δ)) atTop≤C*δ) ∧
    (∀ θ : SpineType,∀ h : ℕ→ℕ,
      Tendsto (fun N : ℕ => (h N:ℝ)*(N:ℝ)^(-((1:ℝ)/2))) atTop (𝓝 0) →
        Tendsto (positiveSizeTV θ h) atTop (𝓝 0)) :=
  ⟨growing_prefix_delta_limsup,growing_prefix_TV_tendsto_zero⟩

end WP.V5.Brownian.BC.GrowingPrefixTV

