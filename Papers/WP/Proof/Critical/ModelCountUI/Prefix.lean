import Papers.WP.Proof.Probability.CompactVaguePairing
import Papers.WP.Proof.Probability.AlmostSureContinuousMapping
import Papers.WP.Proof.Probability.PoissonNullWindows
import Papers.WP.Proof.Probability.PointMeasureTopology

/-! Actual prefix evaluation CMT on the original half-line vague space. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u
namespace WP.V5.Stage1.ModelCountUI
open MeasureTheory Set Filter WP.Probability TopologicalSpace
open scoped _root_.Topology NNReal

def prefixReal (S : ℝ≥0) (ξ : PointMeasure ℝ≥0) : ℝ := (ξ.toMeasure (Iic S)).toReal

theorem prefixReal_measurable (S : ℝ≥0) : Measurable (prefixReal S) :=
  (pointMeasure_borel_eval_measurable measurableSet_Iic).ennreal_toReal

theorem prefixReal_continuousAt (S : ℝ≥0) (ξ : PointMeasure ℝ≥0)
    (hξ : ξ.toMeasure {S}=0) : ContinuousAt (prefixReal S) ξ := by
  let f : ℝ≥0→ℝ := (Iic S).indicator (fun _ => 1)
  have he : (fun η : PointMeasure ℝ≥0 => ∫x,f x ∂η.toMeasure)=prefixReal S := by
    funext η
    exact integral_indicator_one measurableSet_Iic
  rw [← he]
  apply pointMeasure_integral_continuousAt_of_ae_continuous f
    (measurable_const.indicator measurableSet_Iic)
    ⟨1,fun x => by by_cases hx : x ≤ S <;> simp only [f,indicator_apply,mem_Iic,hx,
      ite_true,ite_false,norm_one,norm_zero] <;> norm_num⟩
    ⟨Iic S,by
      have heq : Iic S=Icc (0:ℝ≥0) S := by ext x; simp
      rw [heq]
      exact isCompact_Icc,
      by
        intro x hx
        by_contra h
        exact hx (indicator_of_notMem h _)⟩ ξ
  have hn : ∀ᵐx ∂ξ.toMeasure,x ≠ S := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_eq_eq_singleton] using hξ
  filter_upwards [hn] with x hx
  rcases lt_or_gt_of_ne hx with hx|hx
  · apply (show ContinuousAt (fun _ : ℝ≥0 => (1:ℝ)) x from continuousAt_const).congr_of_eventuallyEq
    filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
    have hy' : y < S := hy
    change (Iic S).indicator (fun _ : ℝ≥0 => (1:ℝ)) y=1
    exact indicator_of_mem (show y ∈ Iic S from hy'.le) _
  · apply (show ContinuousAt (fun _ : ℝ≥0 => (0:ℝ)) x from continuousAt_const).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    have hy' : S < y := hy
    change (Iic S).indicator (fun _ : ℝ≥0 => (1:ℝ)) y=0
    exact indicator_of_notMem (show y ∉ Iic S from not_le_of_gt hy') _

theorem prefix_law_of_actual_point_law
    {Ω : ℕ→Type u} [∀g,MeasurableSpace (Ω g)]
    (mu : (g : ℕ)→Measure (Ω g)) (Xi : (g : ℕ)→Ω g→PointMeasure ℝ≥0)
    (hprob : ∀ᶠg in atTop,IsProbabilityMeasure (mu g))
    (hXi : ∀ᶠg in atTop,AEMeasurable (Xi g) (mu g))
    (nu : Measure ℝ≥0) [IsLocallyFiniteMeasure nu]
    (Q : ProbabilityMeasure (PointMeasure ℝ≥0)) (hQ : IsPoissonPointProcessLaw ℝ≥0 nu Q)
    (hLaw : LawConverges mu Xi Q id)
    (S : ℝ≥0) (hS : nu {S}=0) :
    LawConverges mu (fun g X => prefixReal S (Xi g X)) Q (prefixReal S) := by
  let : MetrizableSpace (PointMeasure ℝ≥0) := (pointMeasure_vague_metrizable_secondCountable ℝ≥0).1
  let : SecondCountableTopology (PointMeasure ℝ≥0) := (pointMeasure_vague_metrizable_secondCountable ℝ≥0).2
  apply lawConverges_comp_of_eventually_ae_continuous mu Xi Q id (prefixReal S)
    hprob hXi aemeasurable_id (prefixReal_measurable S) ?_ hLaw
  filter_upwards [poisson_pointMeasure_no_atom_at nu Q hQ S hS] with ξ hξ
  exact prefixReal_continuousAt S ξ hξ
end WP.V5.Stage1.ModelCountUI
