import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingRecordedRecursion

/-! Cancel the positive-length factor when a product coordinate change fixes that factor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift
namespace Fixed
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements

open scoped UpperHalfPlane
variable {S : Fixed}

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {r : ℕ}



theorem positive_total (r : ℕ) : 0 < (positiveLengthMeasure (r := r)) univ := by
  let U := {t : Fin r → ℝ | ∀ i, 0 < t i}
  have hU : IsOpen U := by
    simp only [U,ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hh : positiveLengthMeasure.map (Subtype.val : PositiveLengths r → (Fin r → ℝ)) =
      volume.restrict U := map_comap_subtype_coe hU.measurableSet volume
  have h := congrArg (fun μ : Measure (Fin r → ℝ) => μ univ) hh
  simp only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ] at h
  rw [h]
  exact hU.measure_pos volume ⟨fun _ => 1,fun _ => zero_lt_one⟩

theorem cancel_lengths {X : Type} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {f : X → X} {r : ℕ}
    (h : MeasurePreserving (fun v : PositiveLengths r × X => (v.1,f v.2))
      (positiveLengthMeasure.prod ν) (positiveLengthMeasure.prod ν)) :
    MeasurePreserving f ν ν := by
  let μ : Measure (PositiveLengths r) := positiveLengthMeasure
  let _ : SigmaFinite μ := by
    have hU : MeasurableSet {t : Fin r → ℝ | ∀ i, 0 < t i} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
    apply SigmaFinite.of_map _ (measurable_subtype_coe (p := fun t : Fin r → ℝ =>
      ∀ i, 0 < t i)).aemeasurable
    rw [show μ.map Subtype.val = volume.restrict _ from map_comap_subtype_coe hU volume]
    infer_instance
  obtain ⟨n,hn⟩ := (Measure.exists_measure_inter_spanningSets_pos (μ := μ)
    univ).mpr (positive_total r)
  rw [univ_inter] at hn
  have hf : Measurable f := measurable_snd.comp
    (h.measurable.comp (measurable_prodMk_left (x := positiveOnes r)))
  refine ⟨hf,?_⟩
  ext t ht
  rw [Measure.map_apply hf ht]
  have he := h.measure_preimage (((measurableSet_spanningSets μ n).prod ht).nullMeasurableSet)
  change μ.prod ν (spanningSets μ n ×ˢ (f ⁻¹' t)) = μ.prod ν (spanningSets μ n ×ˢ t) at he
  rw [Measure.prod_prod,Measure.prod_prod] at he
  have he' := congrArg (fun v => (μ (spanningSets μ n))⁻¹ * v) he
  simp only [← mul_assoc,ENNReal.inv_mul_cancel hn.ne' (measure_spanningSets_lt_top μ n).ne,
    one_mul] at he'
  exact he'


end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
