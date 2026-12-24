import Papers.WP.Proof.Geometry.PointedProbabilityDefinitions
import Mathlib

/-! Empirical convergence on the original separable metric carrier. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter ProbabilityTheory TopologicalSpace Function
open scoped Topology NNReal ENNReal ProbabilityTheory

namespace WP.V5.MeasuredGeometry.Sampling

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def empirical (p : ℕ → X) (n : ℕ) : ProbabilityMeasure X :=
  ⟨((n+1:ℕ):ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n+1), Measure.dirac (p i), by
    constructor
    rw [Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const,
      Finset.card_range,nsmul_eq_mul,mul_one]
    exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)⟩

lemma empirical_integral (p : ℕ → X) (n : ℕ) (f : X → ℝ) :
    (∫ x, f x ∂(empirical p n).toMeasure) =
      (∑ i ∈ Finset.range (n+1), f (p i))/(n+1:ℕ) := by
  change (∫ x, f x ∂(((n+1:ℕ):ℝ≥0∞)⁻¹ •
    ∑ i ∈ Finset.range (n+1), Measure.dirac (p i))) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finsetSum_measure (fun i _ => integrable_dirac (f := f) (by simp))]
  simp only [integral_dirac,smul_eq_mul,div_eq_mul_inv,mul_comm]

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μ : ProbabilityMeasure X)
  (ξ : ℕ → Ω → X) (hIndep : Pairwise ((· ⟂ᵢ[P] ·) on ξ))
  (hLaw : ∀ i, HasLaw (ξ i) μ.toMeasure P)

include hIndep hLaw in
private theorem empirical_set (s : Set X) (hs : MeasurableSet s) :
    ∀ᵐ ω ∂P, Tendsto (fun n => empirical (fun i => ξ i ω) n s) atTop (𝓝 (μ s)) := by
  let f : X → ℝ := s.indicator 1
  have hm : Measurable f := measurable_const.indicator hs
  let g (i : ℕ) (ω : Ω) := f (ξ i ω)
  have hfi : Integrable f (P.map (ξ 0)) := by
    rw [(hLaw 0).map_eq]
    exact (integrable_const (1:ℝ)).indicator hs
  have hi : Integrable (g 0) P := hfi.comp_aemeasurable (hLaw 0).aemeasurable
  have hSame (i : ℕ) : IdentDistrib (g i) (g 0) P P :=
    ((hLaw i).identDistrib (hLaw 0)).comp hm
  have hI : Pairwise ((· ⟂ᵢ[P] ·) on g) := fun _ _ h => (hIndep h).comp hm hm
  have hMean : (∫ ω, g 0 ω ∂P) = μ.toMeasure.real s := by
    rw [← integral_indicator_one hs,
      ← integral_map (hLaw 0).aemeasurable hm.aestronglyMeasurable,(hLaw 0).map_eq]
  filter_upwards [strong_law_ae_real g hi hI hSame] with ω hω
  have h := hω.comp (tendsto_add_atTop_nat 1)
  rw [hMean] at h
  apply NNReal.tendsto_coe.mp
  change Tendsto (fun n => (empirical (fun i => ξ i ω) n).toMeasure.real s)
    atTop (𝓝 (μ.toMeasure.real s))
  apply h.congr'
  filter_upwards with n
  rw [← integral_indicator_one hs, empirical_integral]
  rfl

include hIndep hLaw in
theorem empirical_tendsto_ae [SecondCountableTopology X] :
    ∀ᵐ ω ∂P, Tendsto (empirical (fun i => ξ i ω)) atTop (𝓝 μ) := by
  classical
  obtain ⟨b,hb,_,h⟩ := exists_countable_basis X
  let : Countable b := hb.to_subtype
  let U (t : Finset b) : Set X := ⋂ i ∈ t, i.val
  have hU (t : Finset b) : IsOpen (U t) :=
    isOpen_biInter_finset (fun i _ => h.isOpen i.property)
  have hπ : IsPiSystem (range U) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
    refine ⟨s ∪ t,?_⟩
    ext x
    simp only [U, mem_iInter, Finset.mem_union,mem_inter_iff]
    grind
  have hP : (range U).Countable := countable_range U
  filter_upwards [(ae_ball_iff hP).mpr (fun s hs => empirical_set P μ ξ hIndep hLaw s
      (by obtain ⟨t,rfl⟩ := hs; exact (hU t).measurableSet))] with ω hω
  apply hπ.tendsto_probabilityMeasure_of_tendsto_of_mem _ _ hω
  · rintro _ ⟨t,rfl⟩
    exact (hU t).measurableSet
  · intro u hu x hx
    obtain ⟨v,hv,hxv,hvu⟩ := h.exists_subset_of_mem_open hx hu
    let t : Finset b := {⟨v,hv⟩}
    have he : U t = v := by
      ext y
      simp only [U,t, mem_iInter, Finset.mem_singleton, forall_eq]
    exact ⟨v,⟨t,he⟩,(h.isOpen hv).mem_nhds hxv,hvu⟩

end WP.V5.MeasuredGeometry.Sampling
