import Papers.WP.Proof.Probability.V5SpineClassical.J1Opens
import Papers.WP.Proof.Probability.AlmostSureContinuousMapping
import Papers.WP.Proof.Probability.V5TruncatedDistanceStability.WeakStability
import Mathlib.MeasureTheory.Function.Floor

/-! Reading a moving time in the original J1 path is continuous at
continuous limits. This is the evaluation used at the true cut clock. -/

noncomputable section
set_option autoImplicit false

open Filter Set TopologicalSpace MeasureTheory
open scoped Topology ENNReal

namespace WP.Probability.SpineClassical

open SpineClassicalProposal

/-- Along J1 convergence and a simultaneous convergent clock, evaluate
the original path at that same clock. Only continuity at the limiting
time is needed of the limiting path. -/
theorem tendsto_j1_eval_movingTime (x : ℕ → Path) (y : Path)
    (u : ℕ → Time) (t : Time) (hx : Tendsto x atTop (𝓝 y))
    (hu : Tendsto u atTop (𝓝 t)) (hy : ContinuousAt y.val t) :
    Tendsto (fun n => (x n).val (u n)) atTop (𝓝 (y.val t)) := by
  obtain ⟨τ,hτ,hMatch⟩ := (classical_j1_tendsto_iff x y).mp hx
  let v (n : ℕ) := (τ n).symm (u n)
  have hClockBound (n : ℕ) : edist (v n) (u n) ≤ clockError (τ n) := by
    change edist (v n).val (u n).val ≤ _
    have hPoint := le_iSup (fun a : Time => edist ((τ n) a).val a.val) (v n)
    have hv : τ n (v n) = u n := (τ n).apply_symm_apply _
    rw [hv] at hPoint
    rw [edist_comm]
    exact hPoint
  have hv : Tendsto v atTop (𝓝 t) := by
    apply EMetric.tendsto_nhds.2
    intro ε hε
    have hU := EMetric.tendsto_nhds.1 hu (ε / 2) (ENNReal.half_pos hε.ne')
    have hT := hτ.eventually_lt_const (ENNReal.half_pos hε.ne')
    filter_upwards [hU,hT] with n hn hm
    refine (edist_triangle _ (u n) _).trans_lt ?_
    exact (ENNReal.add_lt_add (lt_of_le_of_lt (hClockBound n) hm) hn).trans_le
      (by rw [ENNReal.add_halves])
  have hY : Tendsto (fun n => y.val (v n)) atTop (𝓝 (y.val t)) := hy.tendsto.comp hv
  apply EMetric.tendsto_nhds.2
  intro ε hε
  have hY' := EMetric.tendsto_nhds.1 hY (ε / 2) (ENNReal.half_pos hε.ne')
  have hM := hMatch.eventually_lt_const (ENNReal.half_pos hε.ne')
  filter_upwards [hY',hM] with n hn hm
  have hPoint := le_iSup (fun a : Time => edist ((x n).val ((τ n) a)) (y.val a)) (v n)
  have he : τ n (v n) = u n := (τ n).apply_symm_apply _
  rw [he] at hPoint
  refine (edist_triangle _ (y.val (v n)) _).trans_lt ?_
  exact (ENNReal.add_lt_add (lt_of_le_of_lt hPoint hm) hn).trans_le
    (by rw [ENNReal.add_halves])

/-- The joint readout of the path and its time is continuous at a
continuous limiting path and time. -/
theorem continuousAt_j1_eval_movingTime (y : Path) (t : Time) (hy : ContinuousAt y.val t) :
    ContinuousAt (fun z : Path × Time => z.1.val z.2) (y,t) := by
  obtain ⟨m,_,hmt⟩ := classical_j1_literal_metric
  let : MetricSpace Path := m.replaceTopology hmt.symm
  apply tendsto_iff_seq_tendsto.2
  intro xs hxs
  exact tendsto_j1_eval_movingTime (fun n => (xs n).1) y (fun n => (xs n).2) t
    (continuous_fst.continuousAt.tendsto.comp hxs)
    (continuous_snd.continuousAt.tendsto.comp hxs) hy

private def spineRightGridTime (n k : ℕ) : Time :=
  ⟨min ((k : ℝ) / ((n : ℝ) + 1)) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩

private def spineRightGridIndex (n : ℕ) (t : Time) : ℕ :=
  ⌈((n : ℝ) + 1) * t.val⌉₊

private theorem measurable_spineRightGridIndex (n : ℕ) : Measurable (spineRightGridIndex n) :=
  Nat.measurable_ceil.comp (measurable_const.mul measurable_subtype_coe)

private theorem spineRightGridTime_ge (n : ℕ) (t : Time) :
    t ≤ spineRightGridTime n (spineRightGridIndex n t) := by
  change t.val ≤ min _ 1
  refine le_min ?_ t.property.2
  apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
  rw [mul_comm]
  exact Nat.le_ceil _

private theorem spineRightGridTime_dist_le (n : ℕ) (t : Time) :
    dist (spineRightGridTime n (spineRightGridIndex n t)) t ≤ 1 / ((n : ℝ) + 1) := by
  change dist (spineRightGridTime n (spineRightGridIndex n t)).val t.val ≤ _
  have hOrd : t.val ≤ (spineRightGridTime n (spineRightGridIndex n t)).val :=
    spineRightGridTime_ge n t
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hOrd)]
  have hCeil := Nat.ceil_lt_add_one
    (mul_nonneg (by positivity : 0 ≤ (n : ℝ) + 1) t.property.1)
  have hUpper := (div_le_div_of_nonneg_right hCeil.le
    (by positivity : 0 ≤ (n : ℝ) + 1))
  have hRe : (((n : ℝ) + 1) * t.val + 1) / ((n : ℝ) + 1) =
      t.val + 1 / ((n : ℝ) + 1) := by
    rw [add_div,mul_comm,mul_div_cancel_right₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
  change min _ 1 - t.val ≤ _
  have hU : (spineRightGridIndex n t : ℝ) / ((n : ℝ) + 1) ≤
      t.val + 1 / ((n : ℝ) + 1) := hUpper.trans_eq hRe
  linarith only [hU, min_le_left
    ((spineRightGridIndex n t : ℝ) / ((n : ℝ) + 1)) (1 : ℝ)]

/-- Joint evaluation in the literal path and time is Borel. Approximate
from the right to keep the native right-continuous value at every jump. -/
theorem measurable_j1_eval_movingTime :
    Measurable (fun z : Path × Time => z.1.val z.2) := by
  let A (n : ℕ) (z : Path × Time) := z.1.val (spineRightGridTime n (spineRightGridIndex n z.2))
  have hA (n : ℕ) : Measurable (A n) := by
    intro U hU
    have hUnion : A n ⁻¹' U = ⋃ k : ℕ,
        (fun z : Path × Time => z.1.val (spineRightGridTime n k)) ⁻¹' U ∩
          (fun z : Path × Time => spineRightGridIndex n z.2) ⁻¹' {k} := by
      ext z
      simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
      constructor
      · intro hz
        exact ⟨spineRightGridIndex n z.2, hz, rfl⟩
      · rintro ⟨k,hk,rfl⟩
        exact hk
    rw [hUnion]
    exact MeasurableSet.iUnion fun k => ((((measurable_pi_apply (spineRightGridTime n k)).comp
      (Measurable.of_comap_le le_rfl : Measurable Path.val)).comp measurable_fst) hU).inter
      (((measurable_spineRightGridIndex n).comp measurable_snd) (measurableSet_singleton k))
  apply measurable_of_tendsto_metrizable hA
  apply tendsto_pi_nhds.mpr
  intro z
  let s (n : ℕ) := spineRightGridTime n (spineRightGridIndex n z.2)
  have hs : Tendsto s atTop (𝓝 z.2) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => spineRightGridTime_dist_le n z.2)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hRight : ContinuousWithinAt z.1.val (Ici z.2) z.2 := by
    have hSet : Ici z.2 = insert z.2 (Ioi z.2) := by
      ext x
      simp [le_iff_eq_or_lt,eq_comm]
    rw [hSet]
    exact (z.1.cadlag.isRightContinuous z.2).insert
  have hs' : Tendsto s atTop (𝓝[Ici z.2] z.2) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs,Eventually.of_forall fun n => spineRightGridTime_ge n z.2⟩
  exact hRight.tendsto.comp hs'

open WP.Probability TruncatedDistanceStability in
/-- A clock which converges almost surely to a deterministic time can be
read jointly with a weakly convergent J1 path, at its continuous limit. -/
theorem lawConverges_j1_eval_movingTime
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : ℕ → Ω → Path) (Z : Ω' → Path) (Y : ℕ → Ω → Time) (t : Time)
    (hX : ∀ n, AEMeasurable (X n) μ) (hZ : AEMeasurable Z ν)
    (hY : ∀ n, AEMeasurable (Y n) μ)
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 t))
    (hC : ∀ᵐ ω ∂ν, ContinuousAt (Z ω).val t)
    (hF : LawConverges (fun _ : ℕ => μ) X ν Z) :
    LawConverges (fun _ : ℕ => μ) (fun n ω => (X n ω).val (Y n ω)) ν (fun ω => (Z ω).val t) := by
  obtain ⟨m,_,hmt⟩ := classical_j1_literal_metric
  let : MetricSpace Path := m.replaceTopology hmt.symm
  let : BorelSpace Path := classical_j1_borel
  let : SecondCountableTopology Path := classical_j1_secondCountable
  let A (n : ℕ) (ω : Ω) := (X n ω,t)
  let D (n : ℕ) (ω : Ω) := (X n ω,Y n ω)
  let f (z : Path) := (z,t)
  have hf : Continuous f := continuous_id.prodMk continuous_const
  have hA (n : ℕ) : AEMeasurable (A n) μ := (hX n).prodMk aemeasurable_const
  have hD (n : ℕ) : AEMeasurable (D n) μ := (hX n).prodMk (hY n)
  have hLim := lawConverges_continuous_comp (fun _ : ℕ => μ) X ν Z f hf hF
  let R (n : ℕ) (ω : Ω) := min 1 (dist (Y n ω) t)
  have hRm (n : ℕ) : AEMeasurable (R n) μ :=
    aemeasurable_const.min ((hY n).dist aemeasurable_const)
  have hRi (n : ℕ) : Integrable (R n) μ := by
    apply Integrable.of_bound (hRm n).aestronglyMeasurable 1
    exact ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (le_min zero_le_one dist_nonneg)]
      exact min_le_left _ _
  have hMean : Tendsto (fun n => ∫ ω, R n ω ∂μ) atTop (𝓝 0) := by
    have hPt : ∀ᵐ ω ∂μ, Tendsto (fun n => R n ω) atTop (𝓝 0) := by
      filter_upwards [hT] with ω hω
      have hD' : Tendsto (fun n => dist (Y n ω) t) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hω
      have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      simpa only [R,min_eq_right zero_le_one] using hOne.min hD'
    have hBound (n : ℕ) : ∀ᵐ ω ∂μ, ‖R n ω‖ ≤ (1 : ℝ) := ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (le_min zero_le_one dist_nonneg)]
      exact min_le_left _ _
    simpa using tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ))
      (fun n => (hRi n).aestronglyMeasurable) (integrable_const _) hBound hPt
  have hError (n : ℕ) (ω : Ω) : min 1 (dist (A n ω) (D n ω)) ≤ R n ω := by
    simp [A,D,R,Prod.dist_eq,dist_comm]
  have hPair := lawConverges_of_expected_truncated_distance (fun _ : ℕ => μ) A D ν (f ∘ Z)
    hA hD (hf.measurable.comp_aemeasurable hZ) R hRi hError hMean hLim
  exact lawConverges_comp_of_ae_continuous (fun _ : ℕ => μ) D ν (f ∘ Z) _
    hD (hf.measurable.comp_aemeasurable hZ) measurable_j1_eval_movingTime
    (hC.mono fun ω hω => continuousAt_j1_eval_movingTime (Z ω) t hω) hPair

end WP.Probability.SpineClassical
