import Papers.WP.Proof.Geometry.ActualModifiedArea.ReverseRootLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledWPSphereTopology
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledTransientEvent

/-! Every new-area limit of the actual WP spheres is parabolic. The
original Poincaré criterion is tested on the old-area native limit.
The physical short-collar estimate then transfers its full support
to every weak limit of the actual new-area law. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal UpperHalfPlane ENNReal Topology MatrixGroups Manifold ContDiff

universe u v w z

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot InfiniteAreaClassLaw WP.V5.Brownian.BC.Geometry
open WP.Probability.SpineClassicalProposal
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.ModifiedArea WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry
open WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.V5.MeasuredGeometry.CompactGlobal
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.AnchoredHull

local instance newRootParabolicMetric : MetricSpace ProperGHP := properClassMetric
local instance newRootParabolicSecondCountable : SecondCountableTopology ProperGHP :=
  WP.V5.Local.DoubleSurface.properGHP_secondCountable
local instance newRootParabolicLawBorel : BorelSpace (ProbabilityMeasure ProperGHP) :=
  WP.V5.MeasuredProbability.borelSpace_probabilityMeasure
local instance newRootParabolicIteratedFirstCountable :
    FirstCountableTopology (ProbabilityMeasure (ProbabilityMeasure ProperGHP)) :=
  WP.V5.MeasuredProbability.firstCountableTopology_iterated_probabilityMeasure

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A}

/-- In the original Appendix N.2, every simultaneous new-area weak limit
is parabolic on the actual pointed metric-area class. This uses the
already constructed old-area Poincaré event, so no measurability input
for the full parabolic class event is needed. -/
theorem actual_wp_qstar_all_new_root_limits_parabolic
    (hClassification : SimplyConnectedCompactRiemannSurfaceSphereTarget)
    (hCompactness : UniformClosedSurfaceGHPCompactnessTarget)
    (hNPS : ∀ K : ℝ, 0 < K → NPSUniformSphereGHPTargetAtBound K)
    (hRecognition : ConformalPlaneIsometryRecognition) :
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (Q : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (R : SupportedRealizations) (B : SourceBundle A hc)
        (hs : ∀ k : ℕ, WP.Stable 0 (k+3)) (W : ClassicalWPSource B)
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k)
          (W.typeData 0 (k+3) (hs k)) F)
        (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
        (Slices : ClassicalBorderedSlices W) (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
        (∀ᵐ d ∂νB, ∀ t : Time, (Z d).val t = σ * BB ⟨t.val,t.property.1⟩ d) →
        let read := fun k => wpFilledProperGHPObservation W (hs k)
        let hRead := fun k => measurable_wpFilledProperGHPObservation W (hs k)
        let hOldRead := fun k => (measurable_wp_filled_root_kernels W (hs k) Q).1.aemeasurable
          (μ := wpProbability G 0 (k+3))
        let hNewRead := fun k => (measurable_wp_filled_root_kernels W (hs k) Q).2.aemeasurable
          (μ := wpProbability G 0 (k+3))
        ∃ ν : ProbabilityMeasure ProperGHP, (ν : Measure ProperGHP) = nativeFilledClassLaw R S ∧
          Tendsto (wpOldRootProbability W hs read hRead hOldRead) atTop (𝓝 ν) ∧
          (∀ᵐ c ∂(ν : Measure ProperGHP), ParabolicClass c) ∧
          ∀ (i : ℕ → ℕ) (μ : ProbabilityMeasure ProperGHP), Tendsto i atTop atTop →
            Tendsto (wpNewRootProbability W T MI Slices hs read hRead hNewRead ∘ i) atTop (𝓝 μ) →
            (ν : Measure ProperGHP) ≪ (μ : Measure ProperGHP) ∧
            (μ : Measure ProperGHP) ≪ (ν : Measure ProperGHP) ∧
            ∀ᵐ c ∂(μ : Measure ProperGHP), ParabolicClass c := by
  obtain ⟨σ,hσ,hOld⟩ := actual_wp_qstar_filled_old_root_probability_weak
    (G := G) (H := H) (A := A) (hc := hc)
  refine ⟨σ,hσ,?_⟩
  intro Q F R B hs W D T MI Slices S ΩB _ νB _ BB hBM Z hZ hScale read hRead hOldRead hNewRead
  obtain ⟨ν,hνLaw,hν⟩ := hOld Q F R B hs W D S ΩB νB BB hBM Z hZ hScale
  obtain ⟨J,hJ,hIn⟩ := actual_wp_filled_spheres_in_compact_measured_class hCompactness W hs
  obtain ⟨C,hC,hKC⟩ := wp_uniform_new_root_laws_in_compact_set W hs J hJ hIn
  have hSphere (n : ℕ) (hn : WP.Stable 0 n) (X : G.Moduli 0 n (fun _ => 0)) :
      let C := (W.typeData 0 n hn).sourceCusps X
      let := C.discrete
      let := C.free
      Nonempty (WP.Topology.StandardOrientable.PairModel (FilledWPSphere W hn X) ∅ 0 0) := by
    have hn' : 2 < n := by simpa [WP.Stable] using hn
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k+3 := ⟨n-3,by omega⟩
    exact actual_wp_filled_sphere_pairModel hClassification (N := k+1) (by omega) W F (D k) X
  let E := nativeFilledTransientClassSet R
  obtain ⟨_,_,_,_,_,hNull⟩ := exists_wp_filled_root_limits_null_of_deterministic_new_limits
    W T MI Slices hs read hRead hOldRead hNewRead hC hKC ν hν
    (B := E) (nativeFilledTransientClassSet_nullMeasurable Q R)
    (fun k X q hk hq => le_antisymm
      ((measure_mono (nativeFilledTransientClassSet_subset_nonparabolic R hRecognition)).trans_eq
        (ae_iff.mp (actual_wp_deterministic_filled_limit_parabolic W hNPS hSphere hs k X q hk hq)))
      zero_le)
  rw [hνLaw] at hNull
  have hPara := native_filled_class_parabolic_ae_of_transient_class_set_null Q R S hRecognition ν
    hνLaw hNull
  refine ⟨ν,hνLaw,hν,hPara,fun i μ hi hμ => ?_⟩
  have hAC := wp_filled_root_weak_mutually_absolutelyContinuous W T MI Slices hs read hRead
    hOldRead hNewRead i ν μ (hν.comp hi) hμ
  exact ⟨hAC.1,hAC.2,ae_iff.mpr (hAC.2 (ae_iff.mp hPara))⟩

/-- Simultaneous old- and new-root limits on the original smooth filled
surfaces, with the source metric and kernel witnesses constructed internally. -/
theorem actual_wp_qstar_all_new_root_limits_parabolic_with_metric_dictionary
    (hClassification : SimplyConnectedCompactRiemannSurfaceSphereTarget)
    (hCompactness : UniformClosedSurfaceGHPCompactnessTarget)
    (hNPS : ∀ K : ℝ, 0 < K → NPSUniformSphereGHPTargetAtBound K)
    (hRecognition : ConformalPlaneIsometryRecognition) :
    ∃ h : SmoothCompactMetricTarget,
    ∃ σ : ℝ, 0 < σ ∧
      ∀ (Q : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
        (R : SupportedRealizations) (B : SourceBundle A hc)
        (hs : ∀ k : ℕ, WP.Stable 0 (k+3)) (W : ClassicalWPSource B)
        (_D : ∀ k : ℕ, ClassicalFiniteWPDictionary B (k+1) (hs k)
          (W.typeData 0 (k+3) (hs k)) F)
        (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
        (Slices : ClassicalBorderedSlices W) (S : ClassicalSpineSource halfType)
        (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
        (BB : ℝ≥0 → ΩB → ℝ), IsBrownianReal BB νB →
        ∀ Z : ΩB → Path, AEMeasurable Z νB →
        (∀ᵐ d ∂νB, ∀ t : Time, (Z d).val t = σ * BB ⟨t.val,t.property.1⟩ d) →
        let read := fun k => wpFilledProperGHPObservationWithMetricDictionary W (hs k) h
        ∃ hRead : ∀ k, MeasurableFilledState W (hs k) (read k),
        ∃ hOldRead : ∀ k, AEMeasurable (oldFilledRootKernel W (hs k) (read k))
          (wpProbability G 0 (k+3)),
        ∃ hNewRead : ∀ k, AEMeasurable (newFilledRootKernel W (hs k) (read k))
          (wpProbability G 0 (k+3)),
        ∃ hMass : ∀ k, IsProbabilityMeasure (newFilledRootLaw W (hs k) (read k)),
        ∃ hLift : NativeSeedLiftExists R,
        let newRoot (k : ℕ) : ProbabilityMeasure ProperGHP :=
          ⟨newFilledRootLaw W (hs k) (read k), hMass k⟩
        ∃ ν : ProbabilityMeasure ProperGHP,
          (ν : Measure ProperGHP) = nativeFilledClassLawWithLiftWitness R hLift S ∧
          Tendsto (wpOldRootProbability W hs read hRead hOldRead) atTop (𝓝 ν) ∧
          (∀ᵐ c ∂(ν : Measure ProperGHP), ParabolicClass c) ∧
          ∀ (i : ℕ → ℕ) (μ : ProbabilityMeasure ProperGHP), Tendsto i atTop atTop →
            Tendsto (newRoot ∘ i) atTop (𝓝 μ) →
            (ν : Measure ProperGHP) ≪ (μ : Measure ProperGHP) ∧
            (μ : Measure ProperGHP) ≪ (ν : Measure ProperGHP) ∧
            ∀ᵐ c ∂(μ : Measure ProperGHP), ParabolicClass c := by
  obtain ⟨σ, hσ, hLimit⟩ := actual_wp_qstar_all_new_root_limits_parabolic
    (G := G) (H := H) (A := A) (hc := hc) hClassification hCompactness hNPS hRecognition
  refine ⟨Classical.smooth_compact_metric_dictionary, σ, hσ, ?_⟩
  intro Q F R B hs W D T MI Slices S ΩB _ νB _ BB hBM Z hZ hScale
  let read := fun k => wpFilledProperGHPObservation W (hs k)
  let hRead := fun k => measurable_wpFilledProperGHPObservation W (hs k)
  let hNew := fun k => (measurable_wp_filled_root_kernels W (hs k) Q).2.aemeasurable
    (μ := wpProbability G 0 (k+3))
  exact ⟨hRead, fun k => (measurable_wp_filled_root_kernels W (hs k) Q).1.aemeasurable,
    hNew, fun k => (wpNewRootProbability W T MI Slices hs read hRead hNew k).property,
    native_seed_lifts_exist R, hLimit Q F R B hs W D T MI Slices S ΩB νB BB hBM Z hZ hScale⟩

end WP.V5.Brownian.BC.WPQStarClassCoupling
