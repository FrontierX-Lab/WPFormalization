import Papers.WP.Proof.Local.AngularChangeLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualBlackKestenPhysicalDurations

/-! The first cut has the law of the original physical duration and moments of every order. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WP.V5.Brownian.BC.StationaryLabelPair
open Common Common.Followup TerminalDictionary SpineKernel
open WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

open FixedCutProduct StationaryNoncoboundary
open RootCone SourceTail ProbabilityTheory
open WP.V5.Brownian.SpineCut
open OrdinaryOffspring

def cutRoot (ω : Trajectory) := (originalBlackKestenStep ω).1.1

def cutLength (ω : Trajectory) := actualBlackMutantPhysicalEdgeLength (cutRoot ω)

theorem measurable_cutRoot : Measurable cutRoot := measurable_originalBlackKestenStep.fst.fst

theorem measurable_cutLength : Measurable cutLength :=
  measurable_actualBlackMutantPhysicalEdgeLength.comp measurable_cutRoot

theorem cutRoot_law (S : SourceFamily) :
    (sourceKernel S halfType).map cutRoot = blackMutantRootMeasure := by
  have h : (sourceKernel S halfType).map originalBlackKestenStep =
      originalBlackKestenRootAndSides.prod (sourceKernel S halfType) :=
    sourceTrajectoryLaw_map_originalBlackKestenStep S (S halfType)
  change (sourceKernel S halfType).map (Prod.fst ∘ Prod.fst ∘ originalBlackKestenStep) = _
  rw [← Measure.map_map measurable_fst (measurable_fst.comp measurable_originalBlackKestenStep),
    ← Measure.map_map measurable_fst measurable_originalBlackKestenStep,h,
    Measure.map_fst_prod,measure_univ,one_smul,originalBlackKestenRootAndSides_map_fst]

theorem cutLength_at_cut (ω : Trajectory) (k : ℕ) (hk : ω ∈ earliestCutEvent k) :
    cutLength ω = k+1 := (originalBlackKestenStep_physicalDuration ω k hk).1

theorem cutLength_moment (S : SourceFamily) (n : ℕ) :
    Integrable (fun ω => (cutLength ω : ℝ) ^ n) (sourceKernel S halfType) := by
  let g (d : BlackMutantRootSeed) : ℝ := actualBlackMutantPhysicalEdgeLength d
  have hg : Measurable g :=
    (measurable_of_countable (fun m : ℕ => (m : ℝ))).comp
      measurable_actualBlackMutantPhysicalEdgeLength
  obtain ⟨δ, hδ, hFinite⟩ := actualBlackMutantPhysicalEdgeLength_exponential_moment
  have hMeas (v : ℝ) : Measurable (fun d => Real.exp (v * g d)) :=
    (measurable_const.mul hg).exp
  have hInt : Integrable (fun d => Real.exp (δ * g d)) blackMutantRootMeasure :=
    (lintegral_ofReal_ne_top_iff_integrable (hMeas δ).aestronglyMeasurable
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mp hFinite
  have hi : 0 ∈ interior (integrableExpSet g blackMutantRootMeasure) := by
    apply mem_interior_iff_mem_nhds.mpr
    refine mem_of_superset (Iio_mem_nhds hδ) ?_
    intro v hv
    apply hInt.mono_nonneg (hMeas v).aestronglyMeasurable
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    exact Eventually.of_forall fun d => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (mem_Iio.mp hv).le (Nat.cast_nonneg _))
  have h := integrable_pow_of_mem_interior_integrableExpSet hi n
  rw [← cutRoot_law S] at h
  exact (integrable_map_measure (hg.pow_const n).aestronglyMeasurable
    measurable_cutRoot.aemeasurable).mp h

end WP.V5.Brownian.BC.StationaryLabelPair
