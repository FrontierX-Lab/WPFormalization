import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledBrownian
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.FilledAreaDictionary
import Papers.WP.Proof.Geometry.ActualModifiedArea.PointedRootMixture
import Papers.WP.Proof.Geometry.WeakProbabilityBorel

/-! The N.2 transfer of deterministic new-area conformal limits
to the actual old-area law of the native BC filling. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open MeasureTheory Set Filter ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology

universe u v w z

namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open Common VertexRoot InfiniteAreaClassLaw WP.V5.Brownian.BC.Geometry
open WP.Probability.SpineClassicalProposal
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.ModifiedArea WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry
open WP.V5.MeasuredGeometry.CompactGlobal WP.External WP.External.HyperbolicPacking
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.AnchoredHull

local instance : MetricSpace ProperGHP := properClassMetric
local instance : SecondCountableTopology ProperGHP := WP.V5.Local.DoubleSurface.properGHP_secondCountable

local instance : BorelSpace (ProbabilityMeasure ProperGHP) :=
  WP.V5.MeasuredProbability.borelSpace_probabilityMeasure

local instance : FirstCountableTopology (ProbabilityMeasure (ProbabilityMeasure ProperGHP)) :=
  WP.V5.MeasuredProbability.firstCountableTopology_iterated_probabilityMeasure

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A}

/-- A compact container of all actual pointed modified spheres gives
a compact container of the corresponding actual uniform root laws. -/
theorem wp_uniform_new_root_laws_in_compact_set
    {B : SourceBundle A hc} (W : ClassicalWPSource B)
    (hs : ∀ k : ℕ, WP.Stable 0 (k+3)) (J : Set ProperGHP) (hJ : IsCompact J)
    (hIn : ∀ k X p, wpFilledProperGHPObservation W (hs k) X p ∈ J) :
    ∃ C : Set (ProbabilityMeasure ProperGHP), IsCompact C ∧
      ∀ k X, wpUniformNewRootLaw W (by omega : 3 ≤ k+3) (hs k)
        (wpFilledProperGHPObservation W (hs k))
        (measurable_wpFilledProperGHPObservation W (hs k)) X ∈ C := by
  let C : Set (ProbabilityMeasure ProperGHP) := {q | ∀ _ : ℕ, q Jᶜ ≤ 0}
  have hC : IsCompact C := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (K := fun _ => J) tendsto_const_nhds (fun _ => hJ) (Or.inr monotone_const)
  refine ⟨C,hC,fun k X _ => ?_⟩
  let q := wpUniformNewRootLaw W (by omega : 3 ≤ k+3) (hs k)
    (wpFilledProperGHPObservation W (hs k)) (measurable_wpFilledProperGHPObservation W (hs k)) X
  have hNull : (q : Measure ProperGHP) Jᶜ = 0 := by
    let P := (W.typeData 0 (k+3) (hs k)).sourceCusps X
    let := P.discrete
    let := P.free
    let : MeasurableSpace (FilledWPSphere W (hs k) X) := borel _
    let f := wpFilledProperGHPObservation W (hs k) X
    let K := newFilledRootKernel W (hs k) (wpFilledProperGHPObservation W (hs k)) X
    have hK : K Jᶜ = 0 := by
      have hf : Measurable f := measurable_wpFilledProperGHPObservation W (hs k) X
      change (Measure.map f (areaMeasure (WP.V5.Spectral.FilledWeightCocycle.actualWeight P))) Jᶜ = 0
      rw [Measure.map_apply hf hJ.isClosed.measurableSet.compl]
      have he : f ⁻¹' Jᶜ = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun p hp => hp (hIn k X p)
      rw [he,measure_empty]
    change ((K univ)⁻¹ • K) Jᶜ = 0
    simp [Measure.smul_apply,hK]
  change q Jᶜ ≤ 0
  apply le_of_eq
  apply ENNReal.coe_eq_zero.mp
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,hNull]

/-- Transfer a universally measurable null event from deterministic
new-area limits of the actual filled WP spheres to the original native
old-area law. The event can be restricted to the native source. -/
theorem actual_wp_qstar_native_filled_null_of_deterministic_filled_limits :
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
        (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = σ * BB ⟨t.val,t.property.1⟩ ω) →
        ∀ J : Set ProperGHP, IsCompact J →
        (∀ k X p, wpFilledProperGHPObservation W (hs k) X p ∈ J) →
        ∀ E : Set ProperGHP,
        (∀ μ : ProbabilityMeasure ProperGHP, NullMeasurableSet E (μ : Measure ProperGHP)) →
        (∀ (k : ℕ → ℕ) (X : ∀ j, G.Moduli 0 (k j+3) (fun _ => 0))
          (q : ProbabilityMeasure ProperGHP),
          Tendsto (fun j => wpModifiedArea W (hs (k j)) (X j)) atTop (𝓝 ⊤) →
          Tendsto (fun j => wpUniformNewRootLaw W (by omega : 3 ≤ k j+3) (hs (k j))
            (wpFilledProperGHPObservation W (hs (k j)))
            (measurable_wpFilledProperGHPObservation W (hs (k j))) (X j)) atTop (𝓝 q) →
          (q : Measure ProperGHP) E = 0) →
        nativeFilledClassLaw R S E = 0 := by
  obtain ⟨σ,hσ,hOld⟩ := actual_wp_qstar_filled_old_root_probability_weak
    (G := G) (H := H) (A := A) (hc := hc)
  refine ⟨σ,hσ,?_⟩
  intro Q F R B hs W D T MI Slices S ΩB _ νB _ BB hBM Z hZ hScale J hJ hIn E hEvent hDet
  obtain ⟨C,hC,hKC⟩ := wp_uniform_new_root_laws_in_compact_set W hs J hJ hIn
  obtain ⟨ν,hνLaw,hν⟩ := hOld Q F R B hs W D S ΩB νB BB hBM Z hZ hScale
  let read := fun k => wpFilledProperGHPObservation W (hs k)
  let hRead := fun k => measurable_wpFilledProperGHPObservation W (hs k)
  let hOldRead := fun k => (measurable_wp_filled_root_kernels W (hs k) Q).1.aemeasurable
    (μ := wpProbability G 0 (k+3))
  let hNewRead := fun k => (measurable_wp_filled_root_kernels W (hs k) Q).2.aemeasurable
    (μ := wpProbability G 0 (k+3))
  obtain ⟨_,_,_,_,_,hNull⟩ := exists_wp_filled_root_limits_null_of_deterministic_new_limits
    W T MI Slices hs read hRead hOldRead hNewRead hC hKC ν hν hEvent hDet
  rw [←hνLaw]
  exact hNull

/-- Once compactness of the actual uniform new-root laws and the
deterministic conformal limit are supplied, the native parabolic-class
support follows for the original BC old-area law. -/
theorem actual_wp_qstar_native_parabolic_support_of_deterministic_filled_limits :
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
        (∀ᵐ ω ∂νB, ∀ t : Time, (Z ω).val t = σ * BB ⟨t.val,t.property.1⟩ ω) →
        ∀ J : Set ProperGHP, IsCompact J →
        (∀ k X p, wpFilledProperGHPObservation W (hs k) X p ∈ J) →
        (∀ μ : ProbabilityMeasure ProperGHP,
          NullMeasurableSet {c : ProperGHP | ¬ ParabolicClass c} (μ : Measure ProperGHP)) →
        (∀ (k : ℕ → ℕ) (X : ∀ j, G.Moduli 0 (k j+3) (fun _ => 0))
          (q : ProbabilityMeasure ProperGHP),
          Tendsto (fun j => wpModifiedArea W (hs (k j)) (X j)) atTop (𝓝 ⊤) →
          Tendsto (fun j => wpUniformNewRootLaw W (by omega : 3 ≤ k j+3) (hs (k j))
            (wpFilledProperGHPObservation W (hs (k j)))
            (measurable_wpFilledProperGHPObservation W (hs (k j))) (X j)) atTop (𝓝 q) →
          ∀ᵐ c ∂(q : Measure ProperGHP), ParabolicClass c) →
        ∀ᵐ c ∂nativeFilledClassLaw R S, ParabolicClass c := by
  obtain ⟨σ,hσ,hTransfer⟩ := actual_wp_qstar_native_filled_null_of_deterministic_filled_limits
    (G := G) (H := H) (A := A) (hc := hc)
  refine ⟨σ,hσ,?_⟩
  intro Q F R B hs W D T MI Slices S ΩB _ νB _ BB hBM Z hZ hScale J hJ hIn hEvent hDet
  apply ae_iff.mpr
  exact hTransfer Q F R B hs W D T MI Slices S ΩB νB BB hBM Z hZ hScale J hJ hIn _ hEvent
    (fun k X q hk hq => ae_iff.mp (hDet k X q hk hq))

end WP.V5.Brownian.BC.WPQStarClassCoupling
