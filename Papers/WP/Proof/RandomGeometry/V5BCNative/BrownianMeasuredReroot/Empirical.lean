import Mathlib

/-! Empirical measures of the independent volume samples used in the
multipointed rerooting argument. The countable strong law is upgraded to
weak convergence on the original compact carrier. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace WP.V5.Brownian.MeasuredReroot

open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace Function

/-- The first `n+1` original marks with their equally weighted area
empirical measure, retaining multiplicities. -/
def empirical {X : Type*} [MeasurableSpace X] (p : ℕ → X) (n : ℕ) : ProbabilityMeasure X :=
  ⟨((n+1:ℕ):ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n+1), Measure.dirac (p i), by
    constructor
    rw [Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _),Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)⟩

/-- Integration against the empirical measure is the original sample
average, including duplicated sample points. -/
theorem empirical_integral {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (p : ℕ → X) (n : ℕ) (f : C(X,ℝ)) :
    (∫ x, f x ∂(empirical p n).toMeasure) = (∑ i ∈ Finset.range (n+1), f (p i))/(n+1:ℕ) := by
  change (∫ x, f x ∂(((n+1:ℕ):ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n+1), Measure.dirac (p i))) = _
  rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    integral_finsetSum_measure (fun i _ => integrable_dirac (f := (f : X → ℝ)) (by simp))]
  simp only [integral_dirac,smul_eq_mul,div_eq_mul_inv,mul_comm]

private theorem integral_diff_le {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X) (f g : C(X,ℝ)) :
    dist (∫ x, f x ∂μ.toMeasure) (∫ x, g x ∂μ.toMeasure) ≤ dist f g := by
  have hf : Integrable (f : X → ℝ) μ.toMeasure := (BoundedContinuousFunction.mkOfCompact f).integrable μ.toMeasure
  have hg : Integrable (g : X → ℝ) μ.toMeasure := (BoundedContinuousFunction.mkOfCompact g).integrable μ.toMeasure
  rw [dist_eq_norm,dist_eq_norm,← integral_sub hf hg]
  have hb : ∀ᵐ x ∂μ.toMeasure, ‖f x-g x‖ ≤ ‖f-g‖ :=
    Eventually.of_forall fun x => (f-g).norm_coe_le_norm x
  simpa only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using
    (norm_integral_le_of_norm_le_const hb)

/-- Weak convergence of the empirical full-carrier area laws, simultaneously
for all continuous tests, from Mathlib's SLLN on a countable dense family. -/
theorem empirical_tendsto_ae {Ω X : Type*} [MeasurableSpace Ω]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Measure Ω) (μ : ProbabilityMeasure X)
    (ξ : ℕ → Ω → X) (hIndep : Pairwise ((· ⟂ᵢ[P] ·) on ξ))
    (hLaw : ∀ i, HasLaw (ξ i) μ.toMeasure P) :
    ∀ᵐ ω ∂P, Tendsto (empirical (fun i => ξ i ω)) atTop (𝓝 μ) := by
  let f : ℕ → C(X,ℝ) := denseSeq _
  have hf : DenseRange f := denseRange_denseSeq _
  have hOne (k : ℕ) : ∀ᵐ ω ∂P,
      Tendsto (fun n => ∫ x, f k x ∂(empirical (fun i => ξ i ω) n).toMeasure)
        atTop (𝓝 (∫ x, f k x ∂μ.toMeasure)) := by
    let g (i : ℕ) (ω : Ω) := f k (ξ i ω)
    have hm : Measurable (f k : X → ℝ) := (f k).continuous.measurable
    have hi : Integrable (g 0) P := by
      exact Integrable.comp_aemeasurable
        (by rw [(hLaw 0).map_eq]; exact (BoundedContinuousFunction.mkOfCompact (f k)).integrable μ.toMeasure)
        (hLaw 0).aemeasurable
    have hSame (i : ℕ) : IdentDistrib (g i) (g 0) P P :=
      ((hLaw i).identDistrib (hLaw 0)).comp hm
    have hI : Pairwise ((· ⟂ᵢ[P] ·) on g) := fun _ _ h => (hIndep h).comp hm hm
    have hMean : (∫ ω, g 0 ω ∂P) = ∫ x, f k x ∂μ.toMeasure := by
      rw [← integral_map (hLaw 0).aemeasurable hm.aestronglyMeasurable,(hLaw 0).map_eq]
    filter_upwards [strong_law_ae_real g hi hI hSame] with ω hω
    have hShift : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
    have h := hω.comp hShift
    rw [hMean] at h
    change Tendsto (fun n : ℕ => (∑ i ∈ Finset.range (n+1), f k (ξ i ω))/((n+1:ℕ):ℝ))
      atTop (𝓝 (∫ x, f k x ∂μ.toMeasure)) at h
    simpa only [empirical_integral] using h
  filter_upwards [ae_all_iff.mpr hOne] with ω hω
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  let g' : C(X,ℝ) := g.toContinuousMap
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨y,⟨k,rfl⟩,hy⟩ := (show Dense (range f) from hf).exists_dist_lt g' (show 0<ε/3 by positivity)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (hω k) (ε/3) (by positivity)
  refine ⟨N,?_⟩
  intro n hn
  let μn := empirical (fun i => ξ i ω) n
  change dist (∫ x, g' x ∂μn.toMeasure) (∫ x, g' x ∂μ.toMeasure) < ε
  have h₁ := integral_diff_le μn g' (f k)
  have h₃ := integral_diff_le μ (f k) g'
  rw [dist_comm (f k) g'] at h₃
  have hmid := hN n hn
  calc
    _ ≤ dist (∫ x, g' x ∂μn.toMeasure) (∫ x, f k x ∂μn.toMeasure) +
      (dist (∫ x, f k x ∂μn.toMeasure) (∫ x, f k x ∂μ.toMeasure) +
        dist (∫ x, f k x ∂μ.toMeasure) (∫ x, g' x ∂μ.toMeasure)) :=
      (dist_triangle _ (∫ x, f k x ∂μn.toMeasure) _).trans
        (add_le_add_right (dist_triangle _ (∫ x, f k x ∂μ.toMeasure) _) _)
    _ < ε := by
      change dist (∫ x, f k x ∂μn.toMeasure) (∫ x, f k x ∂μ.toMeasure) < ε/3 at hmid
      linarith only [h₁,h₃,hy,hmid]

end WP.V5.Brownian.MeasuredReroot
