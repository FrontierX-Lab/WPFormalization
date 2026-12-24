module

public import Papers.WP.Proof.Analysis.CauchyJump.SmoothParameterIntegral
public import Papers.WP.Proof.Analysis.CauchyJump.CompactIntegralPartition
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Distributions Topology

namespace WP.V5.Task2.CriticalMoving.CauchyJump

def supportedRealSlice (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (L : Compacts ℝ) (hL : ∀ t : ℝ, tsupport (fun x ↦ f (t, x)) ⊆ L)
    (t : ℝ) : 𝓓_{L}(ℝ, ℝ) :=
  ⟨fun x ↦ f (t, x), hf.comp (contDiff_const.prodMk contDiff_id),
    fun _ hx ↦ image_eq_zero_of_notMem_tsupport (f := fun y : ℝ ↦ f (t, y))
      (fun he ↦ hx (hL t he))⟩

@[simp]
theorem supportedRealSlice_apply (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (L : Compacts ℝ) (hL : ∀ t : ℝ, tsupport (fun x ↦ f (t, x)) ⊆ L)
    (t x : ℝ) : supportedRealSlice f hf L hL t x = f (t, x) := rfl

def supportedRealIntegral (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {K : Set ℝ} (hK : IsCompact K)
    (L : Compacts ℝ) (hL : ∀ t : ℝ, tsupport (fun x ↦ f (t, x)) ⊆ L) : 𝓓_{L}(ℝ, ℝ) :=
  ⟨fun x ↦ ∫ t in K, f (t, x), contDiff_integral_smooth_slice f hf hK,
    fun x hx ↦ by
      change (∫ t in K, f (t, x)) = 0
      have hZero (t : ℝ) : f (t, x) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y : ℝ ↦ f (t, y))
          (fun he ↦ hx (hL t he))
      simp [hZero]⟩

@[simp]
theorem supportedRealIntegral_apply (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {K : Set ℝ} (hK : IsCompact K)
    (L : Compacts ℝ) (hL : ∀ t : ℝ, tsupport (fun x ↦ f (t, x)) ⊆ L) (x : ℝ) :
    supportedRealIntegral f hf hK L hL x = ∫ t in K, f (t, x) := rfl

/-- Continuous linear maps on the true smooth compact-support topology
commute with the coordinatewise integral of a compactly localized smooth
family. Finite measurable partitions give convergence in every seminorm. -/
theorem map_supportedRealIntegral
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {K : Set ℝ} (hK : IsCompact K)
    (L : Compacts ℝ) (hL : ∀ t : ℝ, tsupport (fun x ↦ f (t, x)) ⊆ L)
    (T : 𝓓_{L}(ℝ, ℝ) →L[ℝ] ℂ) :
    T (supportedRealIntegral f hf hK L hL) =
      ∫ t in K, T (supportedRealSlice f hf L hL t) := by
  let F := supportedRealSlice f hf L hL
  let I := supportedRealIntegral f hf hK L hL
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let P (n : ℕ) : CompactIntegralPartition K (r n) :=
    (compactIntegralPartition_nonempty hK (hr n)).some
  let A (n : ℕ) : 𝓓_{L}(ℝ, ℝ) :=
    ∑ y ∈ (P n).centers, volume.real ((P n).cell y) • F y
  have hFCont : Continuous F := continuous_supported_smooth_family f hf L hL
  have hRadiusT : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hAderiv (n k : ℕ) (x : ℝ) :
      iteratedDeriv k (A n : ℝ → ℝ) x =
        ∑ y ∈ (P n).centers, volume.real ((P n).cell y) *
          iteratedDeriv k (fun t ↦ f (y, t)) x := by
    have hEq : (A n : ℝ → ℝ) =
        fun z ↦ ∑ y ∈ (P n).centers, volume.real ((P n).cell y) * F y z := by
      funext z
      let ev : 𝓓_{L}(ℝ, ℝ) →+ ℝ :=
        { toFun := fun w ↦ w z, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      change ev (A n) = _
      rw [show A n = _ from rfl, map_sum]
      rfl
    rw [hEq, iteratedDeriv_fun_sum]
    · apply Finset.sum_congr rfl
      intro y _
      let c := volume.real ((P n).cell y)
      have he := iteratedDeriv_const_smul_field (n := k) (x := x) c (F y : ℝ → ℝ)
      change iteratedDeriv k (fun z ↦ c * F y z) x =
        c * iteratedDeriv k (F y : ℝ → ℝ) x at he
      exact he
    · intro y _
      exact contDiffAt_const.mul (((F y).contDiff.of_le (by simp)).contDiffAt)
  have hAT : Tendsto A atTop (𝓝 I) := by
    apply (ContDiffMapSupportedIn.withSeminorms ℝ ℝ ℝ ⊤ L).tendsto_nhds A I |>.mpr
    intro k ε hε
    let D : ℝ × ℝ → ℝ := fun p ↦ iteratedDeriv k (fun y ↦ f (p.1, y)) p.2
    have hD : Continuous D := (contDiff_iteratedDeriv_slice f hf k).continuous
    have hUnif := (hK.prod L.isCompact).uniformContinuousOn_of_continuous hD.continuousOn
    let m := (volume : Measure ℝ).real K
    have hm : 0 ≤ m := ENNReal.toReal_nonneg
    let η := ε / (m + 1)
    have hη : 0 < η := div_pos hε (by linarith)
    have hStrict : m * η < ε := by
      have hEq : (m + 1) * η = ε := by dsimp [η]; field_simp
      nlinarith only [hEq, hη]
    obtain ⟨δ, hδ, hBound⟩ := Metric.uniformContinuousOn_iff.mp hUnif η hη
    filter_upwards [hRadiusT (Iio_mem_nhds hδ)] with n hn
    apply lt_of_le_of_lt _ hStrict
    apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ
      (mul_nonneg hm hη.le) k (A n - I)).mpr
    intro x hx
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hC : Continuous (fun y ↦ D (y, x)) :=
      hD.comp (continuous_id.prodMk continuous_const)
    have hSmall (y : K) (hy : y ∈ (P n).centers) (z : ℝ) (hz : z ∈ (P n).cell y) :
        ‖D (z, x) - D (y, x)‖ ≤ η := by
      rw [← dist_eq_norm]
      apply le_of_lt
      apply hBound (z, x) ⟨(P n).cell_subset y hy hz, hx⟩
        (y, x) ⟨y.property, hx⟩
      simpa [Prod.dist_eq, hδ] using ((P n).cell_dist y hy z hz).trans hn
    have hApprox := (P n).norm_integral_sub_weighted_sum_le hK hC.continuousOn hSmall
    have hAn : ContDiffAt ℝ k (A n : ℝ → ℝ) x :=
      ((A n).contDiff.of_le (by simp)).contDiffAt
    have hI : ContDiffAt ℝ k (I : ℝ → ℝ) x := (I.contDiff.of_le (by simp)).contDiffAt
    change ‖iteratedDeriv k ((A n : ℝ → ℝ) - (I : ℝ → ℝ)) x‖ ≤ m * η
    rw [iteratedDeriv_sub hAn hI, norm_sub_rev, hAderiv]
    change ‖iteratedDeriv k (fun v ↦ ∫ t in K, f (t, v)) x -
      ∑ y ∈ (P n).centers, volume.real ((P n).cell y) *
        iteratedDeriv k (fun t ↦ f (y, t)) x‖ ≤ m * η
    rw [iteratedDeriv_integral_smooth_slice f hf hK k]
    exact hApprox
  have hLinear : Tendsto (fun n ↦ T (A n)) atTop (𝓝 (T I)) :=
    T.continuous.continuousAt.tendsto.comp hAT
  have hIntegral : Tendsto (fun n ↦ T (A n)) atTop (𝓝 (∫ t in K, T (F t))) := by
    have hCont : Continuous (fun t ↦ T (F t)) := T.continuous.comp hFCont
    have hUnif := hK.uniformContinuousOn_of_continuous hCont.continuousOn
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let m := (volume : Measure ℝ).real K
    have hm : 0 ≤ m := ENNReal.toReal_nonneg
    let η := ε / (m + 1)
    have hη : 0 < η := div_pos hε (by linarith)
    have hStrict : m * η < ε := by
      have hEq : (m + 1) * η = ε := by dsimp [η]; field_simp
      nlinarith only [hEq, hη]
    obtain ⟨δ, hδ, hBound⟩ := Metric.uniformContinuousOn_iff.mp hUnif η hη
    filter_upwards [hRadiusT (Iio_mem_nhds hδ)] with n hn
    have hSmall (y : K) (hy : y ∈ (P n).centers) (z : ℝ) (hz : z ∈ (P n).cell y) :
        ‖T (F z) - T (F y)‖ ≤ η := by
      rw [← dist_eq_norm]
      exact (hBound z ((P n).cell_subset y hy hz) y y.property
        (((P n).cell_dist y hy z hz).trans hn)).le
    have hApprox := (P n).norm_integral_sub_weighted_sum_le hK hCont.continuousOn hSmall
    rw [dist_eq_norm, norm_sub_rev]
    apply lt_of_le_of_lt _ hStrict
    simpa only [A, map_sum, map_smul] using hApprox
  exact tendsto_nhds_unique hLinear hIntegral

end WP.V5.Task2.CriticalMoving.CauchyJump
