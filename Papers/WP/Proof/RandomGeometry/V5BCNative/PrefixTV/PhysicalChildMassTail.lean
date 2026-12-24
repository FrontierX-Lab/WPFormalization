import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixTV.Limits

/-! The real-threshold actual finite-child and prefix estimates of (Y.6). -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.GrowingPrefixTV

open Common Common.Followup SpineSizeBounds PrefixMassTail
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The finite child in the actual continuous-type spine satisfies the two
real-threshold estimates used in (Y.6), uniformly in the incoming angle. -/
theorem actual_child_real_tail_and_truncated_mean :
    ∃ D : ℝ, 0<D ∧ ∀ θ : SpineType, ∀ x : ℝ, 0<x →
      criticalTreeMeasure θ.val {t | x<(nonrootLeaves t:ℝ)} ≤ ENNReal.ofReal (D/Real.sqrt x) ∧
      (∫ t, if (nonrootLeaves t:ℝ)≤x then (nonrootLeaves t:ℝ) else 0
        ∂criticalTreeMeasure θ.val) ≤ D*Real.sqrt x := by
  obtain ⟨C,hC,hAtoms⟩ := childSizeLaw_uniform_power_bound
  let D := max 1 (4*C)
  have hD₁ : 1≤D := le_max_left _ _
  have hD₄ : 4*C≤D := le_max_right _ _
  refine ⟨D,zero_lt_one.trans_le hD₁,?_⟩
  intro θ x hx
  let μ := criticalTreeMeasure θ.val
  let X : FiniteTree→ℕ := nonrootLeaves
  let _ : IsProbabilityMeasure μ := (finite_and_critical_probability θ.val θ.property 1 (by omega)).2.2
  let N := ⌊x⌋₊
  have hAt : ∀ k : ℕ, 0<k → μ {t | X t=k}≤ENNReal.ofReal (C*(k:ℝ)^(-((3:ℝ)/2))) := by
    intro k hk
    change criticalTreeMeasure θ.val {t | t.1.numLeaves=k}≤_
    rw [← childSizeLaw_atom θ.val k]
    exact hAtoms θ k hk
  have hNx : (N:ℝ)≤x := Nat.floor_le hx.le
  have hCut (t : FiniteTree) : (X t:ℝ)≤x ↔ X t≤N :=
    by simpa only [not_lt] using (not_congr (Nat.floor_lt (n:=X t) hx.le)).symm
  have hSX : 0<Real.sqrt x := Real.sqrt_pos.mpr hx
  constructor
  · by_cases hx₁ : 1≤x
    · have hN : 0<N := Nat.floor_pos.mpr hx₁
      have hNR : (1:ℝ)≤N := by exact_mod_cast Nat.succ_le_iff.mpr hN
      have hN0 : 0<(N:ℝ) := zero_lt_one.trans_le hNR
      have hS : Real.sqrt x≤2*Real.sqrt (N:ℝ) := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨by positivity,?_⟩
        rw [mul_pow,Real.sq_sqrt hN0.le]
        have hc : x<(N:ℝ)+1 := Nat.lt_floor_add_one x
        linarith only [hc,hNR]
      have hE : {t : FiniteTree | x<(X t:ℝ)}={t | N<X t} :=
        Set.ext fun t => (Nat.floor_lt (n:=X t) hx.le).symm
      change μ {t | x<(X t:ℝ)} ≤ _
      rw [hE]
      refine (atom_power_tail_bound μ X C hC.le hAt N hN).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.rpow_neg hN0.le,←Real.sqrt_eq_rpow,←div_eq_mul_inv]
      calc
        _ ≤ (4*C)/Real.sqrt x := by
          have hSN : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr hN0
          apply (div_le_div_iff₀ hSN hSX).mpr
          have hn := mul_le_mul_of_nonneg_left hS (by positivity : 0≤2*C)
          linarith only [hn]
        _ ≤ _ := div_le_div_of_nonneg_right hD₄ hSX.le
    · have hS : Real.sqrt x≤1 := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (le_of_not_ge hx₁)
      exact prob_le_one.trans (by
        rw [←ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        exact (le_div_iff₀ hSX).mpr (by simpa only [one_mul] using hS.trans hD₁))
  · let f (t : FiniteTree) := if (X t:ℝ)≤x then (X t:ℝ) else 0
    have hf : Measurable f := by
      have hXR : Measurable (fun t : FiniteTree => (X t:ℝ)) :=
        (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp measurable_nonrootLeaves
      exact Measurable.ite (measurableSet_le hXR measurable_const) hXR measurable_const
    have hf₀ (t : FiniteTree) : 0≤f t := by dsimp only [f]; split_ifs <;> positivity
    have hEq : (fun t => ENNReal.ofReal (f t))=truncatedSize N X := by
      funext t
      dsimp only [f,truncatedSize]
      by_cases ht : (X t:ℝ)≤x
      · rw [ite_eq_left ht,ite_eq_left ((hCut t).mp ht),ENNReal.ofReal_natCast]
      · rw [ite_eq_right ht,ite_eq_right (fun h => ht ((hCut t).mpr h)),ENNReal.ofReal_zero]
    change (∫ t,f t ∂μ)≤_
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf₀) hf.aestronglyMeasurable,hEq]
    have hTr := atom_power_truncated_moment_bound μ X measurable_nonrootLeaves C hC.le hAt N
    have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hTr
    rw [ENNReal.toReal_ofReal (by positivity)] at hReal
    rw [←Real.sqrt_eq_rpow] at hReal
    calc
      _ ≤ 2*C*Real.sqrt (N:ℝ) := hReal
      _ ≤ 2*C*Real.sqrt x := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNx) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hC,hD₄]) hSX.le

/-- All physical finite-child and full-spine-prefix assertions of (Y.6)
hold with one uniform constant on the original continuous-type laws. -/
theorem actual_child_and_prefix_mass_bounds_Y6 :
    ∃ D : ℝ, 0<D ∧
      (∀ θ : SpineType, ∀ x : ℝ, 0<x →
        criticalTreeMeasure θ.val {t | x<(nonrootLeaves t:ℝ)} ≤ ENNReal.ofReal (D/Real.sqrt x) ∧
        (∫ t, if (nonrootLeaves t:ℝ)≤x then (nonrootLeaves t:ℝ) else 0
          ∂criticalTreeMeasure θ.val) ≤ D*Real.sqrt x) ∧
      (∀ θ : SpineType, ∀ h : ℕ, ∀ x : ℝ, 0<x →
        prefixMeasure h θ.val {p | x<(prefixMass h p:ℝ)}≤ENNReal.ofReal (D*(h:ℝ)/Real.sqrt x)) := by
  obtain ⟨C,hC,hChild⟩ := actual_child_real_tail_and_truncated_mean
  obtain ⟨M,hM,hPrefix⟩ := actual_prefix_mass_strict_tail_bound
  refine ⟨max C M,hC.trans_le (le_max_left _ _),?_,?_⟩
  · intro θ x hx
    obtain ⟨hTail,hMoment⟩ := hChild θ x hx
    exact ⟨hTail.trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg x))),
      hMoment.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg x))⟩
  · intro θ h x hx
    exact (hPrefix θ h x hx).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg h)) (Real.sqrt_nonneg x)))

#print axioms actual_child_and_prefix_mass_bounds_Y6
end WP.V5.Brownian.BC.GrowingPrefixTV
