import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The common-uniform quantile coupling for real probability laws. -/
noncomputable section
set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace WP.Probability.Skorokhod

/-- Lebesgue probability on the open unit interval, as a law on the real line. -/
def uniformMeasure : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

instance uniformMeasure_probability : IsProbabilityMeasure uniformMeasure :=
  ⟨by simp [uniformMeasure,Real.volume_Ioo]⟩

/-- The lower inverse of the actual distribution function. -/
def quantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then sInf {x | u ≤ cdf μ x} else 0

private theorem cdf_upperSet_nonempty (μ : Measure ℝ) {u : ℝ} (hu : u < 1) :
    {x | u ≤ cdf μ x}.Nonempty := by
  obtain ⟨x,hx⟩ := ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hu)).exists
  exact ⟨x,le_of_lt hx⟩

private theorem cdf_upperSet_bddBelow (μ : Measure ℝ) {u : ℝ} (hu : 0 < u) :
    BddBelow {x | u ≤ cdf μ x} := by
  obtain ⟨x,hx⟩ := ((tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hu)).exists
  refine ⟨x,fun y hy => ?_⟩
  by_contra! hxy
  exact (not_le_of_gt ((monotone_cdf μ hxy.le).trans_lt hx)) hy

/-- Exact order relation of the right-continuous CDF and its lower inverse. -/
theorem quantile_le_iff (μ : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    quantile μ u ≤ x ↔ u ≤ cdf μ x := by
  simp only [quantile,hu,ite_true]
  constructor
  · intro hx
    rw [← (cdf μ).iInf_Ioi_eq x]
    apply le_ciInf
    intro v
    by_contra! hv
    have hvb : (v : ℝ) ≤ sInf {y | u ≤ cdf μ y} :=
      le_csInf (cdf_upperSet_nonempty μ hu.2) (fun y hy => by
        by_contra! hyv
        exact (not_le_of_gt ((monotone_cdf μ hyv.le).trans_lt hv)) hy)
    exact v.property.not_ge (hvb.trans hx)
  · exact csInf_le (cdf_upperSet_bddBelow μ hu.1)

theorem measurable_quantile (μ : Measure ℝ) : Measurable (quantile μ) := by
  classical
  apply measurable_of_Iic
  intro x
  by_cases hx : (0 : ℝ) ≤ x
  · have he : quantile μ ⁻¹' Iic x =
        (Ioo (0 : ℝ) 1 ∩ Iic (cdf μ x)) ∪ (Ioo (0 : ℝ) 1)ᶜ := by
      ext u
      by_cases hu : u ∈ Ioo (0 : ℝ) 1
      · simpa only [mem_preimage,mem_Iic,mem_union,mem_inter_iff,hu,mem_compl_iff,
          true_and,not_true_eq_false,or_false] using quantile_le_iff μ hu x
      · simp [quantile,hu,hx]
    rw [he]
    exact (measurableSet_Ioo.inter measurableSet_Iic).union measurableSet_Ioo.compl
  · have he : quantile μ ⁻¹' Iic x = Ioo (0 : ℝ) 1 ∩ Iic (cdf μ x) := by
      ext u
      by_cases hu : u ∈ Ioo (0 : ℝ) 1
      · simpa only [mem_preimage,mem_Iic,mem_inter_iff,hu,true_and] using quantile_le_iff μ hu x
      · simp [quantile,hu,hx]
    rw [he]
    exact measurableSet_Ioo.inter measurableSet_Iic

private theorem volume_unitInterval_le (y : ℝ) (_hy : 0 ≤ y) (hy' : y ≤ 1) :
    volume (Iic y ∩ Ioo (0 : ℝ) 1) = ENNReal.ofReal y := by
  rcases lt_or_eq_of_le hy' with hy | rfl
  · have hs : Iic y ∩ Ioo (0 : ℝ) 1 = Ioc 0 y := by
      ext u
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans_lt hy⟩⟩
    rw [hs,Real.volume_Ioc,sub_zero]
  · have hs : Iic (1 : ℝ) ∩ Ioo (0 : ℝ) 1 = Ioo 0 1 :=
      inter_eq_right.mpr (fun _ h => h.2.le)
    rw [hs,Real.volume_Ioo,sub_zero]

/-- Pushing the common uniform probability through the lower inverse gives the exact law. -/
theorem map_uniformMeasure_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    uniformMeasure.map (quantile μ) = μ := by
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (measurable_quantile μ) measurableSet_Iic]
  have hSet : quantile μ ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 = Iic (cdf μ x) ∩ Ioo (0 : ℝ) 1 := by
    ext u
    constructor
    · rintro ⟨h,hu⟩
      exact ⟨(quantile_le_iff μ hu x).mp h,hu⟩
    · rintro ⟨h,hu⟩
      exact ⟨(quantile_le_iff μ hu x).mpr h,hu⟩
  rw [uniformMeasure,Measure.restrict_apply ((measurable_quantile μ) measurableSet_Iic),hSet,
    volume_unitInterval_le _ (cdf_nonneg μ _) (cdf_le_one μ _),ofReal_cdf]

/-- A fixed countable dense set of continuity levels suffices for simultaneous quantile convergence. -/
theorem ae_quantile_tendsto_of_cdf (P : ℕ → Measure ℝ) (Q : Measure ℝ)
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure Q]
    (D : Set ℝ) (hCount : D.Countable) (hDense : Dense D)
    (hCDF : ∀ x ∈ D, Tendsto (fun n => cdf (P n) x) atTop (𝓝 (cdf Q x))) :
    ∀ᵐ u ∂uniformMeasure, Tendsto (fun n => quantile (P n) u) atTop (𝓝 (quantile Q u)) := by
  have hCut : ∀ᵐ u ∂uniformMeasure, u ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hAvoidVol : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ cdf Q '' D := by
    rw [ae_iff]
    exact measure_mono_null (fun _ h => not_not.mp h)
      ((hCount.image (cdf Q)).measure_zero (volume : Measure ℝ))
  have hAvoid : ∀ᵐ u ∂uniformMeasure, u ∉ cdf Q '' D := ae_restrict_of_ae hAvoidVol
  filter_upwards [hCut,hAvoid] with u hu hU
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨l,hl,hlD⟩ := hDense.inter_open_nonempty _ isOpen_Ioo
    (nonempty_Ioo.mpr (by linarith : quantile Q u - ε < quantile Q u))
  obtain ⟨r,hr,hrD⟩ := hDense.inter_open_nonempty _ isOpen_Ioo
    (nonempty_Ioo.mpr (by linarith : quantile Q u < quantile Q u + ε))
  have hLeft : cdf Q l < u := lt_of_not_ge
    (fun he => hl.2.not_ge ((quantile_le_iff Q hu l).mpr he))
  have hRight : u < cdf Q r :=
    lt_of_le_of_ne ((quantile_le_iff Q hu r).mp hr.1.le) (fun he => hU ⟨r,hrD,he.symm⟩)
  filter_upwards [(hCDF l hlD).eventually (Iio_mem_nhds hLeft),
    (hCDF r hrD).eventually (Ioi_mem_nhds hRight)] with n hnL hnR
  have hLower : l < quantile (P n) u := lt_of_not_ge
    (fun h => hnL.not_ge ((quantile_le_iff (P n) hu l).mp h))
  have hUpper : quantile (P n) u ≤ r := (quantile_le_iff (P n) hu r).mpr hnR.le
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hl.1,hr.2,hLower,hUpper]

end WP.Probability.Skorokhod
