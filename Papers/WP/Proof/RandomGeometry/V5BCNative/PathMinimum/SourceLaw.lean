import Papers.WP.Proof.RandomGeometry.V5BCNative.PathMinimum.FiniteGrid
import Papers.WP.Proof.Probability.PointMeasureDilationSlutsky
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! OWN minimum-functional consumption of the actual original Source FCLT.
No physical cactus/area-root assertion is encoded in these statements. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace WP.V5.Brownian.BC.PathMinimum
open WP.Probability WP.Probability.SpineClassicalProposal Common OriginalSourceFCLT

lemma scaled_pathInf_ge_iff (σ : ℝ) (hσ : 0<σ)
    (x : Path) (B : ℝ≥0 → ℝ) (hx : ∀ t : Time, x.val t=σ*B ⟨t.val,t.property.1⟩)
    (a : ℝ) : -σ*a≤pathInf x ↔ ∀ t : ℝ≥0, t≤1 → -a≤B t := by
  rw [le_pathInf_iff]
  constructor
  · intro h t ht
    have heq : (⟨t.val,t.property⟩ : ℝ≥0)=t := rfl
    have h1 := h (⟨t.val,⟨t.property,by exact_mod_cast ht⟩⟩ : Time)
    rw [hx,heq] at h1
    nlinarith
  · intro h t
    rw [hx]
    have h1 := h ⟨t.val,t.property.1⟩ (by exact_mod_cast t.property.2)
    nlinarith

/-- The same positive variance scale works before every fixed initial angle,
including 0, and before every genuine original three-field Source. -/
theorem actual_source_pathInf_law :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (θ : SpineType) (S : ClassicalSpineSource θ)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (B : ℝ≥0 → ΩB → ℝ), IsBrownianReal B νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) →
          LawConverges (fun _ : ℕ => S.probability)
            (fun h ω => pathInf (sourceLabelPath h ω.val)) νB (fun ω => pathInf (Z ω)) := by
  obtain ⟨σ,hσ,hLaw⟩ := actual_source_raw_fclt_integer_scale
  refine ⟨σ,hσ,?_⟩
  intro θ S ΩB _ νB _ B hB Z hZ hr
  exact lawConverges_continuous_comp _ _ _ _ pathInf continuous_pathInf
    (hLaw θ S ΩB νB B hB Z hZ hr)

/-- Closed-event Portmanteau for ALL labels k<=h (including both endpoints).
No independence between labels and any root decoration is asserted. -/
theorem actual_source_label_minimum_limsup :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (θ : SpineType) (S : ClassicalSpineSource θ)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (B : ℝ≥0 → ΩB → ℝ), IsBrownianReal B νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) →
          ∀ a : ℝ,
          limsup (fun h : ℕ => S.probability {ω | ∀ k≤h,
            -σ*a≤trajectoryLabel ω.val k/Real.sqrt (h : ℝ)}) atTop ≤
              νB {ω | ∀ t : ℝ≥0, t≤1 → -a≤B t ω} := by
  obtain ⟨σ,hσ,hLaw⟩ := actual_source_pathInf_law
  refine ⟨σ,hσ,?_⟩
  intro θ S ΩB _ νB _ B hB Z hZ hr a
  have hX (h : ℕ) : AEMeasurable (fun ω : Spine θ.val =>
      pathInf (sourceLabelPath h ω.val)) S.probability :=
    (measurable_pathInf.comp ((measurable_sourceLabelPath h).comp measurable_subtype_coe)).aemeasurable
  have hY : AEMeasurable (fun ω => pathInf (Z ω)) νB := measurable_pathInf.comp_aemeasurable hZ
  have hd := (lawConverges_iff_tendstoInDistribution _ _ _ _ hX hY).mp
    (hLaw θ S ΩB νB B hB Z hZ hr)
  have hb := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hd.tendsto
    (isClosed_Ici : IsClosed (Ici (-σ*a)))
  change limsup (fun h : ℕ => S.probability.map
    (fun ω => pathInf (sourceLabelPath h ω.val)) (Ici (-σ*a))) atTop ≤
      νB.map (fun ω => pathInf (Z ω)) (Ici (-σ*a)) at hb
  simp only [Measure.map_apply_of_aemeasurable (hX _) measurableSet_Ici,
    Measure.map_apply_of_aemeasurable hY measurableSet_Ici] at hb
  have heq (h : ℕ) :
      {ω : Spine θ.val | pathInf (sourceLabelPath h ω.val) ∈ Ici (-σ*a)}=
        {ω : Spine θ.val | ∀ k≤h, -σ*a≤trajectoryLabel ω.val k/Real.sqrt (h : ℝ)} := by
    ext ω
    exact sourceLabelPath_inf_ge_iff h ω.val (-σ*a)
  have heqB : (fun ω => pathInf (Z ω)) ⁻¹' Ici (-σ*a) =ᵐ[νB]
      {ω | ∀ t : ℝ≥0, t≤1 → -a≤B t ω} := by
    filter_upwards [hr] with ω hω
    exact propext (scaled_pathInf_ge_iff σ hσ (Z ω) (fun t => B t ω) hω a)
  change limsup (fun h : ℕ => S.probability
    {ω | pathInf (sourceLabelPath h ω.val) ∈ Ici (-σ*a)}) atTop ≤
      νB ((fun ω => pathInf (Z ω)) ⁻¹' Ici (-σ*a)) at hb
  simpa only [heq,measure_congr heqB] using hb

/-- The native probabilistic minimum bound, with a universal Gaussian
constant and the actual common positive variance scale. The independent
reflection principle is the existing reviewed classical head. -/
theorem actual_source_label_minimum_bound :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (θ : SpineType) (S : ClassicalSpineSource θ)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (B : ℝ≥0 → ΩB → ℝ), IsBrownianReal B νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
          (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) →
          ∀ a : ℝ, 0≤a →
          limsup (fun h : ℕ => S.probability {ω | ∀ k≤h,
            -σ*a≤trajectoryLabel ω.val k/Real.sqrt (h : ℝ)}) atTop ≤
              ENNReal.ofReal (Real.sqrt (2/Real.pi)*a) := by
  obtain ⟨σ,hσ,hbound⟩ := actual_source_label_minimum_limsup
  refine ⟨σ,hσ,?_⟩
  intro θ S ΩB _ νB _ B hB Z hZ hr a ha
  apply (hbound θ S ΩB νB B hB Z hZ hr a).trans
  rw [←ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal
    (WP.V5.Brownian.Classical.brownian_minimum_reflection νB B hB a ha).2

end WP.V5.Brownian.BC.PathMinimum
