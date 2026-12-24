import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenUnitSource
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Testing the weak unit source with compact positive-level cutoffs gives
the exact physical Dirichlet energy on each open positive slab. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory Metric InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

private def slabCutoff (a b : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  min 1 (max 0 ((n + 1 : ℝ) * (t - a))) * min 1 (max 0 ((n + 1 : ℝ) * (b - t)))

private theorem slabCutoff_continuous (a b : ℝ) (n : ℕ) :
    Continuous (slabCutoff a b n) := by
  unfold slabCutoff
  fun_prop

private theorem slabCutoff_eq_zero_of_le (a b : ℝ) (n : ℕ) (t : ℝ) (ht : t ≤ a) :
    slabCutoff a b n t = 0 := by
  have h : (n + 1 : ℝ) * (t - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr ht)
  unfold slabCutoff
  rw [max_eq_left h, min_eq_right zero_le_one, zero_mul]

private theorem slabCutoff_eq_zero_of_ge (a b : ℝ) (n : ℕ) (t : ℝ) (ht : b ≤ t) :
    slabCutoff a b n t = 0 := by
  have h : (n + 1 : ℝ) * (b - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr ht)
  unfold slabCutoff
  rw [max_eq_left h, min_eq_right zero_le_one, mul_zero]

private theorem slabCutoff_nonneg (a b : ℝ) (n : ℕ) (t : ℝ) :
    0 ≤ slabCutoff a b n t := by
  unfold slabCutoff
  positivity

private theorem slabCutoff_le_one (a b : ℝ) (n : ℕ) (t : ℝ) :
    slabCutoff a b n t ≤ 1 := by
  unfold slabCutoff
  refine (mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans ?_
  exact min_le_left _ _

private theorem slabCutoff_eventually_one (a b t : ℝ) (h : t ∈ Ioo a b) :
    ∀ᶠ n : ℕ in atTop, slabCutoff a b n t = 1 := by
  have h₁ : 0 < t - a := sub_pos.mpr h.1
  have h₂ : 0 < b - t := sub_pos.mpr h.2
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((t - a)⁻¹) ((b - t)⁻¹))
  filter_upwards [eventually_ge_atTop N] with n hn
  have h0 : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hLeft : 1 ≤ (n + 1 : ℝ) * (t - a) := by
    rw [← div_le_iff₀ h₁, one_div]
    linarith only [le_max_left ((t - a)⁻¹) ((b - t)⁻¹), hN, h0]
  have hRight : 1 ≤ (n + 1 : ℝ) * (b - t) := by
    rw [← div_le_iff₀ h₂, one_div]
    linarith only [le_max_right ((t - a)⁻¹) ((b - t)⁻¹), hN, h0]
  unfold slabCutoff
  rw [max_eq_right (zero_le_one.trans hLeft), max_eq_right (zero_le_one.trans hRight),
    min_eq_left hLeft, min_eq_left hRight, one_mul]

private theorem slabCutoff_integral_tendsto (a b : ℝ) (hab : a ≤ b) :
    Tendsto (fun n : ℕ => ∫ t in a..b, slabCutoff a b n t) atTop (𝓝 (b - a)) := by
  have h := tendsto_integral_of_dominated_convergence (μ := (volume : Measure ℝ).restrict (Ioo a b))
    (F := slabCutoff a b) (f := fun _ => 1) (fun _ => 1)
    (fun n => (slabCutoff_continuous a b n).aestronglyMeasurable)
    (integrable_const 1)
    (fun n => Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (slabCutoff_nonneg a b n t)]
      exact slabCutoff_le_one a b n t)
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
      tendsto_nhds_of_eventually_eq (slabCutoff_eventually_one a b t ht))
  have hM : (∫ _t in Ioo a b, (1 : ℝ)) = b - a := by
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  simp only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact hM ▸ h

private theorem slabCutoff_primitive (a b : ℝ) (n : ℕ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ deriv φ = slabCutoff a b n ∧
      (∀ s ≤ a, φ s = 0) ∧ (∀ s ≥ b, φ s = φ b) ∧ φ b = ∫ t in a..b, slabCutoff a b n t := by
  let f := slabCutoff a b n
  let φ (x : ℝ) := ∫ t in a..x, f t
  have hC := slabCutoff_continuous a b n
  have hDer (x : ℝ) : HasDerivAt φ (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable a x)
      (hC.stronglyMeasurableAtFilter _ _) hC.continuousAt
  have he : deriv φ = f := funext fun x => (hDer x).deriv
  refine ⟨φ, contDiff_one_iff_deriv.mpr ⟨fun x => (hDer x).differentiableAt, he.symm ▸ hC⟩,
    he, ?_, ?_, rfl⟩
  · intro s hs
    change (∫ t in a..s, f t) = 0
    rw [← intervalIntegral.integral_zero (a := a) (b := s)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_ge hs]
    exact fun t ht => slabCutoff_eq_zero_of_le a b n t ht.2
  · intro s hs
    change (∫ t in a..s, f t) = ∫ t in a..b, f t
    rw [← intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable a b)
      (hC.intervalIntegrable b s)]
    have hZ : (∫ t in b..s, f t) = 0 := by
      rw [← intervalIntegral.integral_zero (a := b) (b := s)]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hs]
      exact fun t ht => slabCutoff_eq_zero_of_ge a b n t ht.1
    rw [hZ, add_zero]

/-- Physical energy on a positive open slab of the actual Green function
equals the level difference. No regular-value premise on the endpoints
is needed, and no surface coarea theorem is used. -/
theorem actual_green_gradient_energy_slabs
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hCompact : IsCompact (closure U))
    (o : OrbitSurface Γ) (ho : o ∈ U) (u : OrbitSurface Γ → ℝ)
    (hCont : ContinuousOn u (closure U \ {o})) (hBdy : ∀ q ∈ frontier U, u q = 0)
    (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (hUnit : HasGreenUnitSource Γ U o u hHarmonic)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ q in {q ∈ U \ {o} | a < u q ∧ u q < b},
      (greenGradientNorm Γ U o u hHarmonic q) ^ 2 ∂OrbitSurface.area Γ) = b - a := by
  let O := U \ {o}
  let S := {q ∈ O | a < u q ∧ u q < b}
  let w := greenGradientNorm Γ U o u hHarmonic
  let A := OrbitSurface.area Γ
  have hO : IsOpen O := hU.sdiff isClosed_singleton
  have hC : ContinuousOn u O := hCont.mono (sdiff_subset_sdiff subset_closure Subset.rfl)
  have hS : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    have hN := hO.mem_nhds hq.1
    exact inter_mem hN ((hC.continuousAt hN).preimage_mem_nhds (isOpen_Ioo.mem_nhds hq.2))
  let Dlo := positiveGreenSuperlevel U o u (a / 2)
  let Dhi := positiveGreenSuperlevel U o u (b + 1)
  have hLo := positive_green_superlevel_open_and_closure U hU o ho u hCont hBdy hPole (a / 2)
    (half_pos ha)
  have hHi := positive_green_superlevel_open_and_closure U hU o ho u hCont hBdy hPole (b + 1)
    (by linarith only [ha, hab])
  let K := closure Dlo \ Dhi
  have hK : IsCompact K := hCompact.of_isClosed_subset (isClosed_closure.sdiff hHi.1)
    (fun _ hq => closure_mono (fun _ h => h.1) hq.1)
  have hKO : K ⊆ O := by
    intro q hq
    refine ⟨hLo.2 hq.1, ?_⟩
    intro h
    exact hq.2 (h.symm ▸ (show o ∈ Dhi from ⟨ho, Or.inl rfl⟩))
  have hSK : S ⊆ K := by
    intro q hq
    have hN : a / 2 < u q := by linarith only [hq.2.1, ha]
    refine ⟨subset_closure ⟨hq.1.1, Or.inr hN⟩, ?_⟩
    rintro ⟨_, h | h⟩
    · exact hq.1.2 h
    · linarith only [hq.2.2, h]
  have hW := greenGradientNorm_continuousOn Γ U o u hHarmonic hU
  have hI : IntegrableOn (fun q => (w q) ^ 2) S A := (hW.pow 2).mono hKO
    |>.integrableOn_of_subset_isCompact hK hS.measurableSet hSK
      (ne_top_of_le_ne_top (hK.measure_lt_top (μ := A)).ne (measure_mono hSK))
  let f (n : ℕ) (q : OrbitSurface Γ) := slabCutoff a b n (u q) * (w q) ^ 2
  have hLim : Tendsto (fun n => ∫ q in S, f n q ∂A) atTop (𝓝 (∫ q in S, (w q) ^ 2 ∂A)) := by
    refine tendsto_integral_of_dominated_convergence (fun q => (w q) ^ 2) (fun n => ?_) hI
      (fun n => Eventually.of_forall fun q => ?_) ?_
    · have hF : ContinuousOn (f n) S :=
        ((slabCutoff_continuous a b n).comp_continuousOn (hC.mono fun _ hq => hq.1)).mul
          ((hW.pow 2).mono fun _ hq => hq.1)
      exact hF.aestronglyMeasurable hS.measurableSet
    · rw [Real.norm_of_nonneg (mul_nonneg (slabCutoff_nonneg a b n (u q)) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (slabCutoff_le_one a b n (u q))
    · filter_upwards [ae_restrict_mem hS.measurableSet] with q hq
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [slabCutoff_eventually_one a b (u q) hq.2] with n hn
      simp only [f, hn, one_mul]
  have hEq (n : ℕ) : (∫ q in S, f n q ∂A) = ∫ t in a..b, slabCutoff a b n t := by
    obtain ⟨φ, hφ, hDer, hφlow, hφhigh, hVal⟩ := slabCutoff_primitive a b n
    have hEnergy := actual_green_energy_cutoff_of_unit_source Γ U hU hCompact o ho u hCont
      hBdy hPole hHarmonic hUnit a b ha φ hφ hφlow hφhigh
    rw [hDer, hVal] at hEnergy
    rw [← hEnergy]
    change (∫ q in S, f n q ∂A) = ∫ q in O, f n q ∂A
    have hSub : S ⊆ O := fun _ hq => hq.1
    have hInd : (∫ q in O, S.indicator (f n) q ∂A) = ∫ q in S, f n q ∂A := by
      rw [setIntegral_indicator hS.measurableSet, inter_eq_right.mpr hSub]
    rw [← hInd]
    apply setIntegral_congr_fun hO.measurableSet
    intro q hq
    by_cases hMem : q ∈ S
    · rw [indicator_of_mem hMem]
    · rw [indicator_of_notMem hMem]
      have hn : ¬(a < u q ∧ u q < b) := fun hh => hMem ⟨hq, hh⟩
      rcases not_and_or.mp hn with h | h
      · simp only [f, slabCutoff_eq_zero_of_le a b n (u q) (le_of_not_gt h), zero_mul]
      · simp only [f, slabCutoff_eq_zero_of_ge a b n (u q) (le_of_not_gt h), zero_mul]
  have hTarget := slabCutoff_integral_tendsto a b hab
  simp_rw [hEq] at hLim
  exact tendsto_nhds_unique hLim hTarget


/-- The exact nonnegative physical energy measure of an original open
positive Green slab. -/
theorem actual_green_gradient_energy_lintegral_slabs
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hCompact : IsCompact (closure U))
    (o : OrbitSurface Γ) (ho : o ∈ U) (u : OrbitSurface Γ → ℝ)
    (hCont : ContinuousOn u (closure U \ {o}))
    (hBdy : ∀ q ∈ frontier U, u q = 0) (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (hUnit : HasGreenUnitSource Γ U o u hHarmonic)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    let w := greenGradientNorm Γ U o u hHarmonic
    (∫⁻ q in {q ∈ U \ {o} | a < u q ∧ u q < b}, ENNReal.ofReal (w q ^ 2)
      ∂OrbitSurface.area Γ) = ENNReal.ofReal (b - a) := by
  let w := greenGradientNorm Γ U o u hHarmonic
  let B := {q ∈ U \ {o} | a < u q ∧ u q < b}
  let A := OrbitSurface.area Γ
  have hE := actual_green_gradient_energy_slabs Γ U hU hCompact o ho u hCont hBdy
    hPole hHarmonic hUnit a b ha hab
  change (∫ q in B, w q ^ 2 ∂A) = b - a at hE
  have hI : IntegrableOn (fun q => w q ^ 2) B A := by
    by_cases h : a = b
    · subst b
      have hB : B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q hq =>
        hq.2.1.not_gt hq.2.2
      simp [hB]
    · by_contra hn
      rw [integral_undef hn] at hE
      exact (sub_pos.mpr (lt_of_le_of_ne hab h)).ne' hE.symm
  change (∫⁻ q in B, ENNReal.ofReal (w q ^ 2) ∂A) = ENNReal.ofReal (b - a)
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun q => sq_nonneg _)), hE]

end WP.V5.Local.ConformalWitness.AnchoredHull
