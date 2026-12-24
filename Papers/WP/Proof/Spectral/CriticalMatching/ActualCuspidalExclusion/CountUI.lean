import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u
namespace WP.V5.Stage1.ActualCuspidalExclusion
open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- A genuine count UI budget turns a vanishing nonzero event into an
expected-count limit. The actual source consumer supplies every hypothesis. -/
theorem dominated_count_lintegral_tendsto_zero
    {Ω:ℕ→Type u}[∀g,MeasurableSpace (Ω g)]
    (μ:(g:ℕ)→Measure (Ω g))(N:(g:ℕ)→Ω g→ℕ)(C:(g:ℕ)→Ω g→ENNReal)
    (hN:∀g,Measurable (N g))(hC:∀g,Measurable (C g))
    (hbound:∀g X,C g X≤(N g X:ENNReal))
    (hBad:Tendsto (fun g=>μ g {X|C g X≠0}) atTop (𝓝 0))
    (hTail:∀δ:ℝ,0<δ→∃K:ℕ,∀ᶠg in atTop,
      (∫⁻X,if K<N g X then (N g X:ENNReal) else 0 ∂μ g)≤ENNReal.ofReal δ) :
    Tendsto (fun g=>∫⁻X,C g X ∂μ g) atTop (𝓝 0):=by
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  by_cases htop:ε=⊤
  · exact Eventually.of_forall (fun _=>htop ▸ le_top)
  let δ:ℝ:=ε.toReal/2
  have hδ:0<δ:=div_pos (ENNReal.toReal_pos hε.ne' htop) (by norm_num)
  obtain ⟨K,hK⟩:=hTail δ hδ
  have hScale:Tendsto (fun g=>(K:ENNReal)*μ g {X|C g X≠0}) atTop (𝓝 0):=by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hBad
      (Or.inr (show (K:ENNReal)≠⊤ from ENNReal.natCast_ne_top K))
  filter_upwards [hK,ENNReal.tendsto_nhds_zero.1 hScale _ (ENNReal.ofReal_pos.mpr hδ)] with g htail hbad
  let E:Set (Ω g):={X|C g X≠0}
  have hE:MeasurableSet E:=(measurableSet_eq_fun (hC g) measurable_const).compl
  have hp (X:Ω g) : C g X≤E.indicator (fun _=>(K:ENNReal)) X+
      (if K<N g X then (N g X:ENNReal) else 0):=by
    by_cases hn:K<N g X
    · rw [ite_eq_left hn]
      exact (hbound g X).trans (le_add_left le_rfl)
    · rw [ite_eq_right hn,add_zero]
      by_cases hc:C g X=0
      · rw [hc]
        exact zero_le
      · rw [Set.indicator_of_mem (show X∈E from hc)]
        exact (hbound g X).trans (by exact_mod_cast le_of_not_gt hn)
  have hT:Measurable (fun X:Ω g=>if K<N g X then (N g X:ENNReal) else 0):=
    (measurable_of_countable (fun m:ℕ=>if K<m then (m:ENNReal) else 0)).comp (hN g)
  calc
    _≤∫⁻X,E.indicator (fun _=>(K:ENNReal)) X+
        (if K<N g X then (N g X:ENNReal) else 0) ∂μ g:=lintegral_mono hp
    _=(K:ENNReal)*μ g E+(∫⁻X,if K<N g X then (N g X:ENNReal) else 0 ∂μ g):=by
      rw [lintegral_add_right _ hT,lintegral_indicator_const hE]
    _≤ENNReal.ofReal δ+ENNReal.ofReal δ:=add_le_add hbad htail
    _=ε:=by
      rw [←ENNReal.ofReal_add hδ.le hδ.le]
      have he:δ+δ=ε.toReal:=by dsimp only [δ];ring
      rw [he,ENNReal.ofReal_toReal htop]

end WP.V5.Stage1.ActualCuspidalExclusion
