import Papers.WP.Proof.Probability.OriginalPinnedRadialWindowResampling

/-! Constant extension of shorter right windows inside the same actual
three-coordinate pinned path. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory ProbabilityTheory WithLp
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

private abbrev Ω := RadialWienerCoordinates
private abbrev P := radialWienerCoordinatesLaw

/-- The original pinned radius read at any nonnegative time. On the
physical lifetime interval it is the original compact pinned radius. -/
def pinnedRadialWiener (T : ℝ≥0) (B : Ω) : C(ℝ≥0,ℝ) :=
  ⟨fun t => ‖(toLp 2 (fun i : Fin 3 => B i t - ((t:ℝ)/(T:ℝ))*B i T) :
    EuclideanSpace ℝ (Fin 3))‖, by
    apply Continuous.norm
    apply (PiLp.continuous_toLp _ _).comp
    exact continuous_pi fun i => by fun_prop⟩

theorem measurable_pinnedRadialWiener (T : ℝ≥0) : Measurable (pinnedRadialWiener T) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun B : Ω => ‖(toLp 2 (fun i : Fin 3 =>
    B i t - ((t:ℝ)/(T:ℝ))* B i T) : EuclideanSpace ℝ (Fin 3))‖)
  apply Measurable.norm
  apply (PiLp.continuous_toLp _ _).measurable.comp
  exact measurable_pi_iff.mpr fun i =>
    ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)).sub
      (measurable_const.mul ((ContinuousMap.measurable_eval T).comp (measurable_pi_apply i)))

theorem wienerPast_pinnedRadialWiener (T : ℝ≥0) (B : Ω) :
    wienerPast T (pinnedRadialWiener T B) = wienerCompactPinnedRadius T B := by
  ext t
  exact (wienerCompactPinnedRadius_apply T B t).symm

/-- Observe a physical radial window after the initial offset. -/
def shiftedCompactWienerReadout (s u : ℝ≥0) (g : C(ℝ≥0,ℝ)) : C(Iic u,ℝ) :=
  g.comp ⟨fun v => s+v.val,by fun_prop⟩

theorem measurable_shiftedCompactWienerReadout (s u : ℝ≥0) :
    Measurable (shiftedCompactWienerReadout s u) := by
  let _ : CompactSpace (Iic u) := compact_wienerTime u
  apply ContinuousMap.measurable_iff_eval.mpr
  intro v
  exact ContinuousMap.measurable_eval (s+v.val)

/-- The same compact window readout expressed without a dependent
parameter for the full pinned lifetime. -/
def radialWindowTripletOnPath (s t u : ℝ≥0) (g : C(ℝ≥0,ℝ)) : RadialWindowTriplet s t u :=
  (wienerPast s g,g (s+t),shiftedCompactWienerReadout s t g,shiftedCompactWienerReadout (s+t) u g)

theorem measurable_radialWindowTripletOnPath (s t u : ℝ≥0) :
    Measurable (radialWindowTripletOnPath s t u) :=
  (measurable_wienerPast s).prodMk ((ContinuousMap.measurable_eval (s+t)).prodMk
    ((measurable_shiftedCompactWienerReadout s t).prodMk (measurable_shiftedCompactWienerReadout (s+t) u)))

private theorem compactRadialWindowTriplet_restrict_wienerPast (s t u v : ℝ≥0)
    (g : C(ℝ≥0,ℝ)) :
    compactRadialWindowTriplet s t u (restrictRadialPrefix (s+t+u) v (wienerPast (s+t+u+v) g)) =
      radialWindowTripletOnPath s t u g := rfl

/-- The two physical windows prior to any strictly earlier right cutoff
carry exactly the same resampling law on the original actual sample. -/
theorem original_pinnedRadial_windowMiddle_resampling_onPath (s t u v : ℝ≥0)
    (hs : 0 < s) (ht : 0 < t) (hv : 0 < v)
    (φ : RadialWindowTriplet s t u → ℝ≥0∞) (hφ : Measurable φ) :
    let F (B : Ω) := radialWindowTripletOnPath s t u (pinnedRadialWiener (s+t+u+v) B)
    (∫⁻ B, φ (F B) ∂P) = ∫⁻ B, resampleCompactRadialMiddle s t u φ (F B) ∂P := by
  have h := original_pinnedRadial_windowMiddle_resampling s t u v hs ht hv φ hφ
  simpa only [← wienerPast_pinnedRadialWiener,compactRadialWindowTriplet_restrict_wienerPast] using h

/-- Continue the literal sampled right window by holding its endpoint
fixed for the remaining time. -/
def extendCompactRadialWindow (c u : ℝ≥0) (g : C(Iic c,ℝ)) : C(Iic u,ℝ) :=
  g.comp ⟨fun t => ⟨min t.val c,mem_Iic.mpr (min_le_right _ _)⟩,by fun_prop⟩

theorem continuous_extendCompactRadialWindow (c u : ℝ≥0) :
    Continuous (extendCompactRadialWindow c u) := by
  let _ : CompactSpace (Iic c) := compact_wienerTime c
  let _ : CompactSpace (Iic u) := compact_wienerTime u
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp (continuous_fst.prodMk
    (show Continuous (fun p : C(Iic c,ℝ) × Iic u => (⟨min p.2.val c,mem_Iic.mpr (min_le_right _ _)⟩ : Iic c)) by
      fun_prop))

/-- Keep a compact path through the cutoff, then hold its value fixed. -/
def clampCompactRadialWindow (u : ℝ≥0) (a : Iic u) (g : C(Iic u,ℝ)) : C(Iic u,ℝ) :=
  g.comp ⟨fun t => ⟨min t.val a.val,mem_Iic.mpr ((min_le_left _ _).trans t.property)⟩,by fun_prop⟩

theorem continuous_clampCompactRadialWindow (u : ℝ≥0) (g : C(Iic u,ℝ)) :
    Continuous (fun a : Iic u => clampCompactRadialWindow u a g) := by
  let _ : CompactSpace (Iic u) := compact_wienerTime u
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact g.continuous.comp (show Continuous (fun p : Iic u × Iic u =>
      (⟨min p.2.val p.1.val,mem_Iic.mpr ((min_le_left _ _).trans p.2.property)⟩ : Iic u)) by
    fun_prop)

theorem clampCompactRadialWindow_terminal (u : ℝ≥0) (g : C(Iic u,ℝ)) :
    clampCompactRadialWindow u ⟨u,mem_Iic.mpr le_rfl⟩ g = g := by
  apply ContinuousMap.ext
  intro t
  change g ⟨min t.val u,mem_Iic.mpr ((min_le_left _ _).trans t.property)⟩ = g t
  congr
  exact min_eq_left t.property

theorem extendCompactRadialWindow_shifted (s u : ℝ≥0) (c : Iic u) (g : C(ℝ≥0,ℝ)) :
    extendCompactRadialWindow c.val u (shiftedCompactWienerReadout s c.val g) =
      clampCompactRadialWindow u c (shiftedCompactWienerReadout s u g) := rfl


private theorem continuous_clampCompactRadialWindow_map (u : ℝ≥0) (a : Iic u) :
    Continuous (clampCompactRadialWindow u a) := by
  let _ : CompactSpace (Iic u) := compact_wienerTime u
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp (continuous_fst.prodMk
    (show Continuous (fun p : C(Iic u,ℝ) × Iic u =>
      (⟨min p.2.val a.val,mem_Iic.mpr ((min_le_left _ _).trans p.2.property)⟩ : Iic u)) by fun_prop))

private def clampTriplet (s t u : ℝ≥0) (a : Iic u) (p : RadialWindowTriplet s t u) :
    RadialWindowTriplet s t u :=
  (p.1,p.2.1,p.2.2.1,clampCompactRadialWindow u a p.2.2.2)

private theorem measurable_clampTriplet (s t u : ℝ≥0) (a : Iic u) :
    Measurable (clampTriplet s t u a) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
    ((continuous_clampCompactRadialWindow_map u a).measurable.comp measurable_snd.snd.snd)))

private theorem continuous_clampTriplet (s t u : ℝ≥0) (p : RadialWindowTriplet s t u) :
    Continuous (fun a : Iic u => clampTriplet s t u a p) :=
  continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
    (continuous_clampCompactRadialWindow u p.2.2.2)))

private theorem clampTriplet_terminal (s t u : ℝ≥0) (p : RadialWindowTriplet s t u) :
    clampTriplet s t u ⟨u,mem_Iic.mpr le_rfl⟩ p = p := by
  rcases p with ⟨L,y,M,R⟩
  unfold clampTriplet
  rw [clampCompactRadialWindow_terminal]

private theorem exists_convergent_innerCutoffs (u : ℝ≥0) (hu : 0 < u) :
    ∃ a : ℕ → Iic u, (∀ n, (a n).val < u) ∧ Tendsto a atTop (𝓝 ⟨u,mem_Iic.mpr le_rfl⟩) := by
  let d (n : ℕ) : ℝ≥0 := u/((n:ℝ≥0)+1)
  have hd (n : ℕ) : d n ≤ u := by
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ≥0)+1)).mpr
    have hOne : (1:ℝ≥0) ≤ (n:ℝ≥0)+1 := by
      simpa using (add_le_add (zero_le (a := (n:ℝ≥0))) (le_rfl : (1:ℝ≥0) ≤ 1))
    exact le_mul_of_one_le_right zero_le hOne
  have fd : Tendsto d atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (u:ℝ)
    simpa only [mul_zero, NNReal.coe_zero, d, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one, mul_one_div] using h
  let a (n : ℕ) : Iic u := ⟨u-d n,mem_Iic.mpr tsub_le_self⟩
  refine ⟨a, fun n => ?_, ?_⟩
  · change u-d n < u
    exact tsub_lt_self hu (by unfold d; positivity)
  · apply tendsto_subtype_rng.mpr
    rw [← NNReal.tendsto_coe] at fd ⊢
    have hc := tendsto_const_nhds (x := (u:ℝ)) |>.sub fd
    simpa only [NNReal.coe_zero,sub_zero,a,NNReal.coe_sub (hd _)] using hc

private theorem nnrealBound {K : Type*} [TopologicalSpace K] (φ : K →ᵇ ℝ≥0) :
    ∃ c : ℝ≥0, ∀ k, φ k ≤ c := by
  let z := BoundedContinuousFunction.const K (0:ℝ≥0)
  have he (b : ℝ≥0) : nndist b 0 = b := by
    apply NNReal.eq
    change dist (b:ℝ) 0 = (b:ℝ)
    rw [dist_zero_right, Real.norm_eq_abs]
    exact abs_of_nonneg b.prop
  refine ⟨nndist φ z, fun k => ?_⟩
  simpa only [z,BoundedContinuousFunction.const_apply,he] using
    (BoundedContinuousFunction.nndist_coe_le_nndist (f := φ) (g := z) k)

private theorem truncated_resampling_in_full_type (s t u : ℝ≥0)
    (hs : 0 < s) (ht : 0 < t) (a : Iic u) (ha : a.val < u)
    (φ : RadialWindowTriplet s t u → ℝ≥0∞) (hφ : Measurable φ) :
    let F (B : Ω) := radialWindowTripletOnPath s t u (pinnedRadialWiener (s+t+u) B)
    (∫⁻ B, φ (clampTriplet s t u a (F B)) ∂P) =
      ∫⁻ B, resampleCompactRadialMiddle s t u φ (clampTriplet s t u a (F B)) ∂P := by
  intro F
  let c := a.val
  let v := u-c
  let A (p : RadialWindowTriplet s t c) : RadialWindowTriplet s t u :=
    (p.1,p.2.1,p.2.2.1,extendCompactRadialWindow c u p.2.2.2)
  have hA : Measurable A := measurable_fst.prodMk (measurable_snd.fst.prodMk
    (measurable_snd.snd.fst.prodMk
      ((continuous_extendCompactRadialWindow c u).measurable.comp measurable_snd.snd.snd)))
  have hv : 0 < v := tsub_pos_of_lt ha
  have hTime : s+t+c+v = s+t+u := by
    change s+t+c+(u-c) = _
    rw [add_assoc,add_comm c (u-c),tsub_add_cancel_of_le a.property]
  have h := original_pinnedRadial_windowMiddle_resampling_onPath s t c v hs ht hv
    (φ ∘ A) (hφ.comp hA)
  simp only [hTime] at h
  exact h

/-- The exact positive scalar bridge resampling identity on the entire
actual finite pinned radial path, with both complete outside windows. -/
theorem original_pinnedRadial_windowMiddle_resampling_full_continuous (s t u : ℝ≥0)
    (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (φ : RadialWindowTriplet s t u →ᵇ ℝ≥0) :
    let F (B : Ω) := radialWindowTripletOnPath s t u (pinnedRadialWiener (s+t+u) B)
    (∫⁻ B, (φ (F B) : ℝ≥0∞) ∂P) =
      ∫⁻ B, resampleCompactRadialMiddle s t u (fun r => (φ r : ℝ≥0∞)) (F B) ∂P := by
  intro F
  let _ : CompactSpace (Iic s) := compact_wienerTime s
  let _ : CompactSpace (Iic t) := compact_wienerTime t
  let _ : CompactSpace (Iic u) := compact_wienerTime u
  let Φ (x : RadialWindowTriplet s t u) := (φ x : ℝ≥0∞)
  have hΦc : Continuous Φ := ENNReal.continuous_coe.comp φ.continuous
  have hF : Measurable F := (measurable_radialWindowTripletOnPath _ _ _).comp
    (measurable_pinnedRadialWiener (s+t+u))
  obtain ⟨a, ha, haLim⟩ := exists_convergent_innerCutoffs u hu
  obtain ⟨c,hc⟩ := nnrealBound φ
  let G (n : ℕ) (B : Ω) := clampTriplet s t u (a n) (F B)
  let F₁ (n : ℕ) (B : Ω) := Φ (G n B)
  let F₂ (n : ℕ) (B : Ω) := resampleCompactRadialMiddle s t u Φ (G n B)
  have hGlim (B : Ω) : Tendsto (fun n => G n B) atTop (𝓝 (F B)) := by
    have h := ((continuous_clampTriplet s t u (F B)).continuousAt.tendsto).comp haLim
    simpa only [Function.comp_def,clampTriplet_terminal] using h
  have hEq (n : ℕ) : (∫⁻ B, F₁ n B ∂P) = ∫⁻ B, F₂ n B ∂P :=
    truncated_resampling_in_full_type s t u hs ht (a n) (ha n) Φ hΦc.measurable
  have hF₁meas (n : ℕ) : Measurable (F₁ n) := hΦc.measurable.comp
    ((measurable_clampTriplet s t u (a n)).comp hF)
  have hF₁lim : ∀ᵐ B ∂P, Tendsto (fun n => F₁ n B) atTop (𝓝 (Φ (F B))) :=
    ae_of_all _ fun B => hΦc.continuousAt.tendsto.comp (hGlim B)
  have hDom₁ (n : ℕ) : F₁ n ≤ᵐ[P] fun _ => (c:ℝ≥0∞) :=
    ae_of_all _ fun _ => ENNReal.coe_le_coe.mpr (hc _)
  have hD₁ := tendsto_lintegral_of_dominated_convergence
    (fun _ => (c:ℝ≥0∞)) hF₁meas hDom₁ (by simp) hF₁lim
  have hΦR := measurable_resampleCompactRadialMiddle s t u Φ hΦc.measurable
  have hF₂meas (n : ℕ) : Measurable (F₂ n) := hΦR.comp
    ((measurable_clampTriplet s t u (a n)).comp hF)
  let κ := originalPositiveBridgeKernel t
  have hDom₂ (n : ℕ) : F₂ n ≤ᵐ[P] fun _ => (c:ℝ≥0∞) * κ.bound := by
    apply ae_of_all
    intro B
    let K := κ (compactRadialWindowHeights s t u (F B))
    change (∫⁻ m, Φ ((G n B).1,(G n B).2.1,m,(G n B).2.2.2) ∂K) ≤ (c:ℝ≥0∞)*κ.bound
    calc
      _ ≤ ∫⁻ _m, (c:ℝ≥0∞) ∂K := lintegral_mono fun _ => ENNReal.coe_le_coe.mpr (hc _)
      _ ≤ _ := by
        rw [lintegral_const]
        exact mul_le_mul' le_rfl (Kernel.measure_le_bound κ _ _)
  have hF₂lim : ∀ᵐ B ∂P, Tendsto (fun n => F₂ n B) atTop
      (𝓝 (resampleCompactRadialMiddle s t u Φ (F B))) := by
    apply ae_of_all
    intro B
    let K := κ (compactRadialWindowHeights s t u (F B))
    let S (p : RadialWindowTriplet s t u) (m : C(Iic t,ℝ)) := (p.1,p.2.1,m,p.2.2.2)
    have hS (p : RadialWindowTriplet s t u) : Continuous (S p) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    have hS' (m : C(Iic t,ℝ)) : Continuous (fun p => S p m) :=
      continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_const.prodMk continuous_snd.snd.snd))
    change Tendsto (fun n => ∫⁻ m, Φ (S (G n B) m) ∂K) atTop
      (𝓝 (∫⁻ m, Φ (S (F B) m) ∂K))
    apply tendsto_lintegral_of_dominated_convergence (fun _ => (c:ℝ≥0∞))
    · exact fun n => hΦc.measurable.comp (hS (G n B)).measurable
    · exact fun _ => ae_of_all _ fun _ => ENNReal.coe_le_coe.mpr (hc _)
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
    · exact ae_of_all _ fun m => (hΦc.continuousAt.tendsto.comp
        ((hS' m).continuousAt.tendsto.comp (hGlim B)))
  have hD₂ := tendsto_lintegral_of_dominated_convergence
    (fun _ => (c:ℝ≥0∞)*κ.bound) hF₂meas hDom₂
    (by rw [lintegral_const,measure_univ,mul_one]
        exact ENNReal.mul_ne_top ENNReal.coe_ne_top (Kernel.bound_lt_top κ).ne) hF₂lim
  exact tendsto_nhds_unique (hD₁.congr hEq) hD₂

end WP.Probability.Wiener
