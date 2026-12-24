import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineCut.BlockRecursion
import Papers.WP.Proof.RandomGeometry.V5BCNative.Common.ClassicalSpine
import Mathlib.Analysis.SpecificLimits.Basic

/-! The same genuine complete-side-tree source has a geometric bound on
finite block avoidance. Its cylinder equations are proved canonical inputs;
no hitting probability or desired law is a Source field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.SpineCut
open BC.Common TerminalDictionary

def neverCross (θ : SpineType) : Set (Spine θ.val) :=
  {w | ∀ i : ℕ,(w.val (2*i),w.val (2*i+1))∉goodPair}

lemma source_prefix_event (θ : SpineType) (S : ClassicalSpineSource θ) (n h : ℕ) :
    S.probability {w | noCrossings n h (takePrefix h w.val)}=
      orderedPrefixKernel h θ {p | noCrossings n h p} := by
  have hc:=congrArg (fun μ : Measure (PrefixData h)=>μ {p | noCrossings n h p}) (S.cylinders h)
  rw [Measure.map_apply (measurable_spinePrefix θ h) (measurableSet_noCrossings n h)] at hc
  rw [orderedPrefixKernel_eq_actual]
  exact hc

theorem actual_source_avoidance_bound : ∃ q : ℝ,0≤q ∧ q<1 ∧
    ∀ θ : SpineType,∀ S : ClassicalSpineSource θ,∀ n : ℕ,
      S.probability {w | noCrossings n (2*n) (takePrefix (2*n) w.val)}≤ENNReal.ofReal (q^n) := by
  obtain ⟨q,hq,hq1,hbad⟩:=actual_pair_bad_bound
  refine ⟨q,hq,hq1,?_⟩
  intro θ S n
  rw [source_prefix_event]
  exact avoidance_power_bound q hq hbad n (2*n) le_rfl θ

lemma neverCross_subset_prefix (θ : SpineType) (n : ℕ) :
    neverCross θ⊆{w | noCrossings n (2*n) (takePrefix (2*n) w.val)} := by
  intro w hw i hi
  exact hw i.val

theorem actual_source_neverCross_zero (θ : SpineType) (S : ClassicalSpineSource θ) :
    S.probability (neverCross θ)=0 := by
  obtain ⟨q,hq,hq1,hbound⟩:=actual_source_avoidance_bound
  have ht : Tendsto (fun n : ℕ=>ENNReal.ofReal (q^n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1)
  have hzero : S.probability (neverCross θ)≤0 :=
    ge_of_tendsto ht (Eventually.of_forall (fun n=>
      (measure_mono (μ:=S.probability) (neverCross_subset_prefix θ n)).trans (hbound θ S n)))
  exact le_antisymm hzero (zero_le)

theorem actual_source_ae_cross (θ : SpineType) (S : ClassicalSpineSource θ) :
    ∀ᵐ w ∂S.probability,∃ i : ℕ,(w.val (2*i),w.val (2*i+1))∈goodPair := by
  rw [ae_iff]
  simpa only [neverCross,not_exists] using actual_source_neverCross_zero θ S

end WP.V5.Brownian.SpineCut
