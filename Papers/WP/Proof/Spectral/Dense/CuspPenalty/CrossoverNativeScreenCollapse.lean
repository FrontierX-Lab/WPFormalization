import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CrossoverActualSpectralReadout
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverGoodProbability
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseSpectrumPoint
import Papers.WP.Proof.Probability.CompactVaguePairingMeasurable

/-! The actual finite-cubic spectral conclusion from a measured marked
screen. All selections and cutoff trials occur on one literal sampled
parent, including the physical deletion of nested pairs. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology BigOperators Classical
universe u v w z

namespace WP.V5.DenseCapCount
open WP WP.External WP.External.HyperbolicPacking WP.Probability
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.Stage1.PointPrefix WP.V5.DenseShifts WP.V5.DenseGeometry
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.CuspOpening WP.Geometry.HyperbolicThin WP.RandomGeometry

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (T : MulticurveTopology.{u,v,w,z} G H)

/-- The intrinsic cutoff on the exact native singleton child used by
the centered P.2 trial, with the specified original budgets. -/
def nativeCrossoverCapHasCutoff {g n : ℕ}
    (β : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (X : G.Moduli g n (fun _=>0)) (s : NativeCrossoverCandidates A hc T β X)
    (a e : ℝ≥0∞) : Prop :=
  let B := A.model g n X
  let l := chosenSourceLift B.surface
  let _ : DiscreteTopology l.group := chosenSourceLift_discrete B.surface
  let _ : IsCancelSMul l.group ℍ := chosenSourceLift_free B.surface
  let σ := s.2.2.val
  let F := MarkedCut.orderedCut l.group (nativeTuple B (hc g n X) l σ)
  let d := nativeCrossoverPlanarVertex A hc T β X s
  let z := nativeMarkedCutChildPoint B (hc g n X) l (β X) σ d
  HasOpeningCutoff (pieceGroup l.group F z)
    (OrbitSurface.projection (pieceGroup l.group F z) '' pieceDomain l.group F z) a e

def nativeCrossoverCapHasCutoffAtLift {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (lift : SL2Lift (sourceDeck (A.model g n X).surface))
    (labels : Fin n ≃ ParabolicCuspClass lift.group)
    (s : NativeCrossoverCandidatesAtLift A hc T X lift labels) (a e : ℝ≥0∞) : Prop :=
  let B := A.model g n X
  letI := source_lift_discrete B.surface lift
  letI := source_lift_free B.surface lift
  let σ := s.2.2.val
  let F := MarkedCut.orderedCut lift.group (nativeTuple B (hc g n X) lift σ)
  let d := nativeCrossoverPlanarVertexAtLift A hc T X lift labels s
  let z := nativeMarkedCutChildPoint B (hc g n X) lift labels σ d
  HasOpeningCutoff (pieceGroup lift.group F z)
    (OrbitSurface.projection (pieceGroup lift.group F z) '' pieceDomain lift.group F z) a e

variable (W : ClassicalWPSource SB) (hG : SourceGraphCertificates W)
  (readout : P2SpectrumReadout W hG) (Slices : ClassicalBorderedSlices W)
  (MI : MirzakhaniIntegration G H T) (C₀ : CollarGeometry G H T) (n : ℕ → ℕ)
  (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _=>0), Fin (n g) ≃
    ParabolicCuspClass (chosenSourceLift (A.model g (n g) X).surface).group)
local notation "M" g:max => G.Moduli g (n g) (fun _=>0)
local notation "μ" g:max => wpProbability G g (n g)
local notation "C" g:max X:max => NativeCrossoverCandidates A hc T (β g) X

/-- The shortfall event in the actual cubic spectral theorem is Borel
on the original WP sequence. -/
theorem original_cubic_spectral_prefix_shortfall_measurable
    (g m r : ℕ) (J : ℝ≥0) :
    MeasurableSet {X : G.Moduli g m (fun _=>0) |
      (readout.point g m X).count ℝ≥0 (nnrealPrefixWindow J) < r} := by
  have h := readout.measurable g m
  exact measurableSet_lt ((pointMeasure_vague_count_measurable _).comp h) measurable_const

include Slices MI C₀ in
/-- The finite-cubic branch of (18.2) follows on the true spectrum from
the marked screen's vanishing first moment and its native O.2 cutoff.
The cap enumeration, deletion, dimension and spectral scaling are proved. -/
theorem original_cubic_wp_spectral_prefix_of_native_screen (hn : DenseGrowth n)
    (c : ℝ) (hcubic₀ : 0<c) (hcubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (hLabels : ∀ g (hs : WP.Stable g (n g)), SourceLabelsAgree A hc (β g) W hs)
    (b Cₐ Cₑ : ℝ) (hb : 0<b) (hA : 0≤Cₐ) (hE : 0<Cₑ)
    (bad : ∀ g (X : M g), C g X → Prop) (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hρ₀ : ∀ᶠ g in atTop, 0 ≤ ρ g)
    (hBad : ∀ᶠ g in atTop,
      let B (X : M g) := ((nativeCrossoverFailures A hc T (β g) X (bad g X)).card:ℝ≥0∞)
      let m := ∫ X : M g, (originalCrossoverCapCount H X:ℝ) ∂μ g
      Measurable B ∧ (∫⁻ X, B X ∂μ g) ≤ ENNReal.ofReal (ρ g*m))
    (hAccept : ∀ᶠ g in atTop, ∀ (X : M g) (s : C g X), ¬bad g X s →
      let L := crossoverCapLength g
      let K : ℝ := crossoverCutoffSize g
      let Y := crossoverTileThreshold g + 2 + b⁻¹
      nativeCrossoverCapHasCutoff T (β g) X s
        (ENNReal.ofReal (Cₐ*(Real.sqrt K+L))) (ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L^2*Y)))) :
    ∀ (r : ℕ) (J : ℕ → ℝ≥0),
      (∀ᶠ g in atTop, supercriticalScale P g (n g) * crossoverTrialThreshold b Cₑ g ≤ (J g : ℝ)) →
      Tendsto (fun g => (μ g).real {X | (readout.point g (n g) X).count
        ℝ≥0 (nnrealPrefixWindow (J g)) < r}) atTop (𝓝 0) := by
  intro r J hJ
  let m g := ∫ X : M g, (originalCrossoverCapCount H X:ℝ) ∂μ g
  obtain ⟨E,hMeas,hProb,hKeep⟩ := native_crossover_good_caps_fraction A hc T W Slices MI C₀ n β
    hn c hcubic₀ hcubic hLabels bad ρ hρ hρ₀ hBad
  have hm : Tendsto m atTop atTop :=
    original_crossover_cap_count_mean_tendsto_atTop H T MI n hn c hcubic₀ hcubic
  have hProb₀ := WP.Spectral.wpProbability_eventually_probability P G n
    ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)
  have hCompl : Tendsto (fun g => (μ g).real (E g)ᶜ) atTop (𝓝 0) := by
    have ht : Tendsto (fun g => 1-(μ g).real (E g)) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub hProb
    apply ht.congr'
    filter_upwards [hProb₀] with g hg
    let : IsProbabilityMeasure (μ g) := hg
    exact (probReal_compl_eq_one_sub (hMeas g)).symm
  have hδ : (0:ℝ) < 2*epsilon := by norm_num [epsilon]
  have hP₂ := original_cubic_p2_prefix_from_native_cutoffs W hG readout n hn c hcubic₀ hcubic
    b Cₐ Cₑ hb hA hE r J hJ
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hCompl
  filter_upwards [hP₂,hKeep,hm.eventually_ge_atTop ((r:ℝ)*4),hAccept,eventually_ge_atTop (1:ℕ),
    crossover_cap_length_tendsto_zero.eventually_lt_const hδ] with g hP₂ hKeep hm₀ hAccept hg hL
  let : IsFiniteMeasure (μ g) := wpProbability_isFinite G g (n g)
  refine measureReal_mono ?_ (measure_ne_top (μ g) _)
  intro X hX hEX
  have hBadPoint : (readout.point g (n g) X).count ℝ≥0
      (nnrealPrefixWindow (J g)) < r := hX
  apply (not_lt_of_ge ?_) hBadPoint
  let U := nativeCrossoverGood A hc T (β g) X (bad g X)
  have hU : r ≤ U.card := by
    have hK := hKeep X hEX
    have h : (r:ℝ) ≤ (U.card:ℝ) := by change m g/4 ≤ (U.card:ℝ) at hK; linarith
    exact_mod_cast h
  have hU' : r ≤ Fintype.card ↥U := by simpa only [Fintype.card_coe]
  let E₀ : Fin r ↪ ↥U := (Fin.castLEEmb hU').trans (Fintype.equivFin ↥U).symm.toEmbedding
  let s (i : Fin r) : C g X := (E₀ i).val
  have hs : Function.Injective s := Subtype.val_injective.comp E₀.injective
  let σ (i : Fin r) := (s i).2.2.val
  let d (i : Fin r) := nativeCrossoverPlanarVertex A hc T (β g) X (s i)
  let k (i : Fin r) := (s i).1.val+2
  refine hP₂ X (β g X) σ d k (fun i => crossover_cap_band_size (s i).1.property)
    (fun i => native_crossover_planar_vertex_shape A hc T (β g) X (s i)) ?_ ?_
  · intro i j hij
    exact native_crossover_cap_chambers_disjoint A hc T (β g) X hg hL (s i) (s j) (hs.ne hij)
      (native_crossover_good_incomparable A hc T (β g) X (bad g X) (E₀ i).property (E₀ j).property)
  · intro i
    exact hAccept X (s i)
      (native_crossover_good_accepts A hc T (β g) X (bad g X) (E₀ i).property)

end WP.V5.DenseCapCount
