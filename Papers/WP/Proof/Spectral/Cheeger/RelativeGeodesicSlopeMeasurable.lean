import Papers.WP.Proof.Analysis.MetricRelaxation

/-! A countable representation of the pointwise inner metric slope. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace WP.Analysis.MetricRelaxation

variable {X : Type*} [MetricSpace X]

private def sampledSlope (f : X → ℝ) (r : ℝ) (x y : X) : ℝ≥0∞ := by
  classical
  exact if y ≠ x ∧ dist y x < r then ENNReal.ofReal (|f y - f x| / dist y x) else 0

private theorem puncturedSup_eq_dense {d : ℕ → X} (hd : DenseRange d)
    (f : X → ℝ) (hf : Continuous f) (x : X) (r : ℝ) :
    (⨆ y : {y : X // y ≠ x ∧ dist y x < r},
      ENNReal.ofReal (|f y.val - f x| / dist y.val x)) =
      ⨆ n : ℕ, sampledSlope f r x (d n) := by
  classical
  let q := fun y => ENNReal.ofReal (|f y - f x| / dist y x)
  apply le_antisymm
  · refine iSup_le fun y => ?_
    let U := ({x} : Set X)ᶜ ∩ Metric.ball x r
    have hU : IsOpen U := isClosed_singleton.isOpen_compl.inter Metric.isOpen_ball
    have hyU : y.val ∈ U := ⟨y.property.1, y.property.2⟩
    have hqcont : ContinuousAt q y.val := by
      apply ENNReal.continuous_ofReal.continuousAt.comp
      exact (continuous_abs.continuousAt.comp
        (hf.continuousAt.sub continuousAt_const)).div
        ((continuous_id.dist continuous_const).continuousAt)
        (dist_ne_zero.mpr y.property.1)
    let : NeBot (𝓝[Set.range d] y.val) :=
      mem_closure_iff_nhdsWithin_neBot.mp (hd y.val)
    change q y.val ≤ _
    apply le_of_tendsto (hqcont.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[Set.range d] y.val ≤ 𝓝 y.val))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hU.mem_nhds hyU)] with z hz hzU
    obtain ⟨n, rfl⟩ := hz
    have hz' : d n ≠ x ∧ dist (d n) x < r := hzU
    exact le_iSup_of_le n (by simp [q, sampledSlope, hz'])
  · refine iSup_le fun n => ?_
    unfold sampledSlope
    split_ifs with hn
    · exact le_iSup_of_le ⟨d n, hn⟩ le_rfl
    · exact zero_le

private def positiveRadii (n : ℕ) : {r : ℝ // 0 < r} :=
  ⟨((n : ℝ) + 1)⁻¹, by positivity⟩

private theorem exists_radius_lt {r : ℝ} (hr : 0 < r) :
    ∃ n, (positiveRadii n).val < r := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
  refine ⟨n, ?_⟩
  change ((n : ℝ) + 1)⁻¹ < r
  rw [← one_div, one_div_lt (by positivity) hr]
  linarith only [hn]

private theorem localSlope_eq_sequence (f : X → ℝ) (x : X) :
    localSlope f x = ⨅ n : ℕ,
      ⨆ y : {y : X // y ≠ x ∧ dist y x < (positiveRadii n).val},
        ENNReal.ofReal (|f y.val - f x| / dist y.val x) := by
  unfold localSlope
  apply le_antisymm
  · exact le_iInf fun n => iInf_le _ (positiveRadii n)
  · refine le_iInf fun r => ?_
    obtain ⟨n, hn⟩ := exists_radius_lt r.property
    refine (iInf_le _ n).trans (iSup_le fun y => ?_)
    exact le_iSup_of_le ⟨y.val, y.property.1, y.property.2.trans hn⟩ le_rfl

/-- Continuous functions have Borel measurable upper local metric slope on a
separable metric space. This uses the same punctured slope as metric relaxation. -/
theorem measurable_localSlope_of_continuous [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (f : X → ℝ) (hf : Continuous f) :
    Measurable (localSlope f) := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h =>
    let : IsEmpty X := h
    intro s hs
    have heq : (localSlope f ⁻¹' s : Set X) = ∅ := by
      ext x
      exact isEmptyElim x
    rw [heq]
    exact MeasurableSet.empty
  | inr h =>
    let : Nonempty X := h
    let d := TopologicalSpace.denseSeq X
    have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq X
    have heq : localSlope f = fun x => ⨅ n : ℕ, ⨆ k : ℕ,
        sampledSlope f (positiveRadii n).val x (d k) := by
      funext x
      rw [localSlope_eq_sequence]
      simp_rw [puncturedSup_eq_dense hd f hf x]
    rw [heq]
    refine Measurable.iInf fun n => Measurable.iSup fun k => ?_
    let r := (positiveRadii n).val
    have hdist : Measurable (fun x : X => dist (d k) x) :=
      (continuous_const.dist continuous_id).measurable
    have hnum : Measurable (fun x => |f (d k) - f x|) :=
      continuous_abs.measurable.comp (measurable_const.sub hf.measurable)
    have hclosed : IsClosed {x : X | d k = x} := isClosed_eq continuous_const continuous_id
    have hU : MeasurableSet {x | d k ≠ x ∧ dist (d k) x < r} :=
      hclosed.isOpen_compl.measurableSet.inter
        (measurableSet_lt hdist measurable_const)
    unfold sampledSlope
    exact Measurable.ite hU (hnum.div hdist).ennreal_ofReal measurable_const

end WP.Analysis.MetricRelaxation
