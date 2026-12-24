import Papers.WP.Proof.Probability.PointMeasureDefinitions
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Stage1.ActualCompactMean
open Set Filter MeasureTheory WP.Probability
open scoped _root_.Topology

def clip (M x:ℝ) : ℝ:=max (-M) (min M x)

lemma clip_continuous (M:ℝ) : Continuous (clip M):=
  continuous_const.max (continuous_const.min continuous_id)

lemma clip_eq_self (M x:ℝ)(hx:|x|≤M) : clip M x=x:=by
  rw [clip,min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]

lemma clip_abs_le (M x:ℝ)(hM:0≤M) : |clip M x|≤M:=by
  apply abs_le.mpr
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

lemma clip_abs_le_self (M x:ℝ)(hM:0≤M) : |clip M x|≤|x|:=by
  by_cases hx:|x|≤M
  · rw [clip_eq_self M x hx]
  · exact (clip_abs_le M x hM).trans (le_of_not_ge hx)

lemma clip_error_le_tail (M x:ℝ)(hM:0≤M) :
    |x-clip M x|≤ if M < |x| then |x| else 0:=by
  by_cases hx:M < |x|
  · rw [ite_eq_left hx]
    by_cases hlo:x≤-M
    · have hx0:x≤0:=hlo.trans (by linarith)
      rw [clip,min_eq_right (by linarith),max_eq_left hlo,
        abs_of_nonpos (by linarith),abs_of_nonpos hx0]
      linarith
    · have hhi:M≤x:=by
        by_contra hn
        have habs:|x|≤M:=abs_le.mpr ⟨by linarith,by linarith⟩
        exact hx.not_ge habs
      rw [clip,min_eq_left hhi,max_eq_right (by linarith),
        abs_of_nonneg (by linarith),abs_of_nonneg (hM.trans hhi)]
      linarith
  · rw [ite_eq_right hx,clip_eq_self M x (le_of_not_gt hx),sub_self,abs_zero]

lemma clip_nat_tendsto (x:ℝ) : Tendsto (fun n:ℕ=>clip n x) atTop (𝓝 x):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [(tendsto_natCast_atTop_atTop: Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop).eventually_ge_atTop |x|] with n hn
  exact (clip_eq_self n x hn).symm

def clippedTest {E:Type u}[TopologicalSpace E](F:E→ℝ)(hF:Continuous F)
    (M:ℝ)(hM:0≤M) : BoundedContinuousFunction E ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x=>clip M (F x),(clip_continuous M).comp hF⟩ (2*M)
    (fun x y=>by
      rw [dist_eq_norm,Real.norm_eq_abs]
      change |clip M (F x)-clip M (F y)|≤2*M
      exact (abs_sub _ _).trans (by linarith [clip_abs_le M (F x) hM,clip_abs_le M (F y) hM]))

/-- Internal bounded-test truncation step for varying probability spaces.
The source application must prove its actual tail bound; no statistical
conclusion or test-state estimate is added to a source interface. -/
theorem mean_tendsto_of_law_and_L1_tails
    {E:Type u}[TopologicalSpace E][MeasurableSpace E][BorelSpace E]
    {Ω:ℕ→Type v}[∀n,MeasurableSpace (Ω n)]
    {ΩL:Type w}[MeasurableSpace ΩL]
    (μ:(n:ℕ)→Measure (Ω n))(X:(n:ℕ)→Ω n→E)
    (Q:Measure ΩL)[IsProbabilityMeasure Q](Z:ΩL→E)
    (F:E→ℝ)(hF:Continuous F)
    (hp:∀ᶠn in atTop,IsProbabilityMeasure (μ n))
    (hm:∀n,Measurable (X n))(hZ:AEMeasurable Z Q)
    (hI:∀ᶠn in atTop,Integrable (fun x=>F (X n x)) (μ n))
    (hIQ:Integrable (fun z=>F (Z z)) Q)
    (hLaw:LawConverges μ X Q Z)
    (hTail:∀ε:ℝ,0<ε→∃M0:ℕ,∀M:ℕ,M0≤M→∀ᶠn in atTop,
      (∫x,if (M:ℝ) < |F (X n x)| then |F (X n x)| else 0 ∂μ n)≤ε) :
    Tendsto (fun n=>∫x,F (X n x) ∂μ n) atTop (𝓝 (∫z,F (Z z) ∂Q)):=by
  have hlim:Tendsto (fun M:ℕ=>∫z,clip M (F (Z z)) ∂Q) atTop (𝓝 (∫z,F (Z z) ∂Q)):=by
    apply tendsto_integral_of_dominated_convergence (fun z=>|F (Z z)|)
    · intro M
      exact (((clippedTest F hF M (by positivity)).continuous.measurable).comp_aemeasurable hZ).aestronglyMeasurable
    · simpa only [Real.norm_eq_abs] using hIQ.norm
    · intro M
      exact Eventually.of_forall (fun z=>by simpa only [Real.norm_eq_abs] using clip_abs_le_self M (F (Z z)) (by positivity))
    · exact Eventually.of_forall (fun z=>clip_nat_tendsto (F (Z z)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M0,hM0⟩:=hTail (ε/3) (by positivity)
  obtain ⟨M,hM,hMQ⟩:=((eventually_ge_atTop M0).and
    ((Metric.tendsto_nhds.mp hlim) (ε/3) (by positivity))).exists
  have htest:=hLaw (clippedTest F hF M (by positivity))
  have hclose:∀ᶠn in atTop,dist (∫x,clip M (F (X n x)) ∂μ n)
      (∫z,clip M (F (Z z)) ∂Q)<ε/3:=
    (Metric.tendsto_nhds.mp htest) (ε/3) (by positivity)
  filter_upwards [hp,hI,hM0 M hM,hclose] with n hpn hin htail hn
  let _:=hpn
  have hmf:Measurable (fun x=>F (X n x)):=hF.measurable.comp (hm n)
  have hic:Integrable (fun x=>clip M (F (X n x))) (μ n):=by
    apply hin.abs.mono' ((clip_continuous M).measurable.comp hmf).aestronglyMeasurable
    exact Eventually.of_forall (fun x=>by simpa only [Real.norm_eq_abs,Function.comp_apply] using clip_abs_le_self M (F (X n x)) (by positivity))
  have hit:Integrable (fun x=>if (M:ℝ) < |F (X n x)| then |F (X n x)| else 0) (μ n):=by
    exact hin.abs.indicator (measurableSet_lt measurable_const (continuous_abs.measurable.comp hmf))
  have herr:dist (∫x,F (X n x) ∂μ n) (∫x,clip M (F (X n x)) ∂μ n)≤ε/3:=by
    rw [dist_eq_norm,←integral_sub hin hic]
    apply (norm_integral_le_integral_norm _).trans
    apply (integral_mono (hin.sub hic).norm hit ?_).trans htail
    intro x
    exact clip_error_le_tail M (F (X n x)) (by positivity)
  calc
    _ ≤ dist (∫x,F (X n x) ∂μ n) (∫x,clip M (F (X n x)) ∂μ n)+
        dist (∫x,clip M (F (X n x)) ∂μ n) (∫z,F (Z z) ∂Q):=dist_triangle _ _ _
    _ ≤ dist (∫x,F (X n x) ∂μ n) (∫x,clip M (F (X n x)) ∂μ n)+
        (dist (∫x,clip M (F (X n x)) ∂μ n) (∫z,clip M (F (Z z)) ∂Q)+
          dist (∫z,clip M (F (Z z)) ∂Q) (∫z,F (Z z) ∂Q)):=
      add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε:=by linarith

end WP.V5.Stage1.ActualCompactMean
