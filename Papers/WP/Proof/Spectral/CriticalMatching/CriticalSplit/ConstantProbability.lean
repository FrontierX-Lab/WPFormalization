import Papers.WP.Proof.Probability.PointMeasureDilationSlutsky

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.CriticalSplit
open Set Filter MeasureTheory WP.Probability
open scoped _root_.Topology

/-- A bounded continuous distance cutoff proves the varying-source
constant-limit implication directly; no independence is required. -/
lemma law_to_dirac_distance_probability {E:Type*}[MetricSpace E]
    [MeasurableSpace E][BorelSpace E][SecondCountableTopology E]
    {Ω:ℕ→Type*}[∀g,MeasurableSpace (Ω g)]
    (μ:(g:ℕ)→Measure (Ω g))(X:(g:ℕ)→Ω g→E)(c:E)
    (hprob:∀ᶠg in atTop,IsProbabilityMeasure (μ g))
    (hX:∀g,Measurable (X g))
    (hLaw:LawConverges μ X (Measure.dirac c) id)
    (δ:ℝ)(hδ:0<δ) :
    Tendsto (fun g=>(μ g).real {ω|δ≤dist (X g ω) c}) atTop (𝓝 0):=by
  let f:BoundedContinuousFunction E ℝ:=BoundedContinuousFunction.mkOfBound
    ⟨(fun x=>min 1 (dist x c/δ)),continuous_const.min (continuous_id.dist continuous_const|>.div_const δ)⟩
    1 (by
      intro x y
      change dist (min 1 (dist x c/δ)) (min 1 (dist y c/δ))≤1
      have hx0:0≤min 1 (dist x c/δ):=le_min (by norm_num) (div_nonneg dist_nonneg hδ.le)
      have hy0:0≤min 1 (dist y c/δ):=le_min (by norm_num) (div_nonneg dist_nonneg hδ.le)
      have hx1:min 1 (dist x c/δ)≤1:=min_le_left _ _
      have hy1:min 1 (dist y c/δ)≤1:=min_le_left _ _
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith)
  have ht:Tendsto (fun g=>∫ω,f (X g ω) ∂μ g) atTop (𝓝 0):=by
    simpa [f] using hLaw f
  apply squeeze_zero' (Eventually.of_forall fun _=>measureReal_nonneg) ?_ ht
  filter_upwards [hprob] with g hg
  let _:=hg
  let B:Set (Ω g):={ω|δ≤dist (X g ω) c}
  have hB:MeasurableSet B:=measurableSet_le measurable_const ((hX g).dist measurable_const)
  have hi:Integrable (fun ω=>f (X g ω)) (μ g):=
    Integrable.of_bound (f.continuous.measurable.comp (hX g)).aestronglyMeasurable ‖f‖
      (Eventually.of_forall (fun ω=>f.norm_coe_le_norm (X g ω)))
  have hb:Integrable (B.indicator (fun _=>1:Ω g→ℝ)) (μ g):=
    (integrable_const 1).indicator hB
  have he:(∫ω,B.indicator (fun _=>1:Ω g→ℝ) ω ∂μ g)=(μ g).real B:=by
    rw [integral_indicator hB]
    simp
  rw [←he]
  apply integral_mono hb hi
  intro ω
  by_cases hω:ω∈B
  · rw [Set.indicator_of_mem hω]
    change 1≤min 1 (dist (X g ω) c/δ)
    apply le_min le_rfl
    exact (le_div_iff₀ hδ).mpr (by simpa [B] using hω)
  · rw [Set.indicator_of_notMem hω]
    exact le_min (by norm_num) (div_nonneg dist_nonneg hδ.le)

end WP.V5.Stage1.CriticalSplit
