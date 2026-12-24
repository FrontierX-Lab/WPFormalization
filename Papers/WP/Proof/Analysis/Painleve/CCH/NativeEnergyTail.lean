import Papers.WP.Proof.Analysis.Painleve.CCH.NativeEnergyRay
import Papers.WP.Proof.Analysis.Painleve.CCH.NativeStableDifference

/-! Genuine positive-ray initial asymptotics of the same native energy.
The coefficient and its sign are proved from the actual Borel expansion,
for every original NativeSmall solution and hence both canonical sides. -/
noncomputable section
namespace WP.Analysis.PainleveNativeEnergy
open Complex Set Filter MeasureTheory PainleveBorel PainleveNativeAsymptotic
open PainleveNativeStable WP.External.PainleveAnalytic
open scoped Topology

/-- Polynomial weighting of an already proved cone remainder, strictly below
its decay order. No exponential or coefficient-matching hypothesis is used. -/
lemma coneDecay_real_weighted_limit {m n : ℕ} {f : ℂ → ℂ} (hf : ConeDecay m f)
    (hnm : n < m) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ n * f (t : ℂ)) atTop (𝓝 0) := by
  obtain ⟨C,R,_hC,hR,hb⟩ :=
    PainleveNativeStable.ConeDecay.real_tail (hf.weaken (by omega : n + 1 ≤ m))
  apply squeeze_zero_norm' (a := fun t : ℝ => C / t)
  · filter_upwards [eventually_ge_atTop R] with t ht
    have ht0 : 0 < t := (zero_lt_one.trans hR).trans_le ht
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg ht0.le]
    calc
      _ ≤ t ^ n * (C / t ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left (hb t ht) (pow_nonneg ht0.le _)
      _ = C / t := by rw [pow_succ]; field_simp
  · exact tendsto_const_nhds.div_atTop tendsto_id

theorem nativeSmall_value_real_scaled_limit (side : Side) (h : ℂ → ℂ)
    (hn : NativeSmall side h) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ 4 * h (t : ℂ)) atTop (𝓝 (-(392 / 625 : ℂ))) := by
  have hh := coneDecay_real_weighted_limit
    (nativeSmall_full_cone_asymptotic side h hn 4) (by norm_num : 4 < 4 + 1)
  have he : (fun t : ℝ => (t : ℂ) ^ 4 * h (t : ℂ)) =ᶠ[atTop]
      (fun t : ℝ => (t : ℂ) ^ 4 * (h (t : ℂ) - nativeTaylorPolynomial 4 (t : ℂ)) -
        (392 / 625 : ℂ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [nativeTaylorPolynomial_four]
    field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
    ring
  have hl : Tendsto (fun t : ℝ =>
      (t : ℂ) ^ 4 * (h (t : ℂ) - nativeTaylorPolynomial 4 (t : ℂ)) - (392 / 625 : ℂ))
      atTop (𝓝 (-(392 / 625 : ℂ))) := by
    simpa only [zero_sub] using hh.sub_const (392 / 625 : ℂ)
  exact hl.congr' he.symm

theorem nativeSmall_velocity_real_scaled_limit (side : Side) (h : ℂ → ℂ)
    (hn : NativeSmall side h) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ 4 * deriv h (t : ℂ)) atTop (𝓝 0) := by
  have hd : ConeDecay 5 (deriv h) := by
    simpa only [iteratedDeriv_one] using
      (nativeSmall_cone_decay side h hn).iteratedDeriv (nativeSmall_cone_analytic side h hn) 1
  exact coneDecay_real_weighted_limit hd (by norm_num : 4 < 5)

/-- The actual leading energy is negative, fixed by the literal native forcing.
It is not a Stokes-constant evaluation and not a pole-sector ACQ estimate. -/
theorem nativeSmall_energy_real_scaled_limit (side : Side) (h : ℂ → ℂ)
    (hn : NativeSmall side h) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ 8 * nativeEnergy h (t : ℂ)) atTop
      (𝓝 (-((392 / 625 : ℂ) ^ 2))) := by
  have hh : Tendsto (fun t : ℝ => h (t : ℂ)) atTop (𝓝 0) := by
    simpa only [pow_zero, one_mul] using
      coneDecay_real_weighted_limit (nativeSmall_cone_decay side h hn) (by norm_num : 0 < 4)
  have hs := nativeSmall_value_real_scaled_limit side h hn
  have hv := nativeSmall_velocity_real_scaled_limit side h hn
  have he := ((hv.pow 2).sub (hs.pow 2)).sub (((hs.pow 2).mul hh).div_const 3)
  convert he using 1
  · funext t
    dsimp only [nativeEnergy, nativeEnergyPolynomial]
    ring
  · norm_num

theorem nativeSmall_energy_real_limit (side : Side) (h : ℂ → ℂ)
    (hn : NativeSmall side h) :
    Tendsto (fun t : ℝ => nativeEnergy h (t : ℂ)) atTop (𝓝 0) := by
  have hh : Tendsto (fun t : ℝ => h (t : ℂ)) atTop (𝓝 0) := by
    simpa only [pow_zero, one_mul] using
      coneDecay_real_weighted_limit (nativeSmall_cone_decay side h hn) (by norm_num : 0 < 4)
  have hd : ConeDecay 5 (deriv h) := by
    simpa only [iteratedDeriv_one] using
      (nativeSmall_cone_decay side h hn).iteratedDeriv (nativeSmall_cone_analytic side h hn) 1
  have hv : Tendsto (fun t : ℝ => deriv h (t : ℂ)) atTop (𝓝 0) := by
    simpa only [pow_zero, one_mul] using
      coneDecay_real_weighted_limit hd (by norm_num : 0 < 5)
  simpa only [nativeEnergy, nativeEnergyPolynomial, zero_pow (by omega : 2 ≠ 0),
    zero_pow (by omega : 3 ≠ 0), sub_zero, zero_sub, neg_zero, zero_div] using
      ((hv.pow 2).sub (hh.pow 2)).sub ((hh.pow 3).div_const 3)

theorem actualNativeEnergy_real_scaled_limit (side : Side) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ 8 * actualNativeEnergy side (t : ℂ)) atTop
      (𝓝 (-((392 / 625 : ℂ) ^ 2))) :=
  nativeSmall_energy_real_scaled_limit side _ (actualNativeSolution_nativeSmall side)

/-- An actual improper-integral limit obtained from finite evolution and the
proved energy limit, rather than assumed integral conservation. -/
theorem actualNativeEnergy_real_flux_limit (side : Side) :
    ∃ R : ℝ, 0 < R ∧ ∀ a : ℝ, R ≤ a →
      Tendsto (fun b : ℝ => ∫ t : ℝ in a..b,
        nativeEnergyFlux (actualNativeSolution side) (t : ℂ)) atTop
        (𝓝 (-actualNativeEnergy side (a : ℂ))) := by
  obtain ⟨R,hR,he⟩ := actualNativeEnergy_real_evolution side
  refine ⟨R,hR,?_⟩
  intro a ha
  have hl : Tendsto (fun b : ℝ =>
      actualNativeEnergy side (b : ℂ) - actualNativeEnergy side (a : ℂ)) atTop
      (𝓝 (-actualNativeEnergy side (a : ℂ))) := by
    simpa only [zero_sub, actualNativeEnergy] using
      (nativeSmall_energy_real_limit side _ (actualNativeSolution_nativeSmall side)).sub_const
        (actualNativeEnergy side (a : ℂ))
  have heq : (fun b : ℝ => ∫ t : ℝ in a..b,
      nativeEnergyFlux (actualNativeSolution side) (t : ℂ)) =ᶠ[atTop]
      (fun b : ℝ => actualNativeEnergy side (b : ℂ) - actualNativeEnergy side (a : ℂ)) := by
    filter_upwards [eventually_ge_atTop R] with b hb
    exact (he a b ha hb).2.symm
  exact hl.congr' heq.symm

end WP.Analysis.PainleveNativeEnergy
