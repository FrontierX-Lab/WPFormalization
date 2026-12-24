import Papers.WP.Proof.Tight.JointTightGeometry
import Papers.WP.Proof.Tight.JointTightSpectrum

/-! The full actual primitive spectrum. The geometric tight test is exactly
strict minimality against all unoriented words in a nonzero filled class.
The two remaining inputs here are orbit integration and geometric surgery
for the same topological partition. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightPointLaw
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest

open WP.Critical WP.Critical.CutGraphData TightChildPieces

local notation "I₀" => jointGeometry.toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison (I₀) (h₀)

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.BasedCarrier
open TightWords TightGeometry WP.Tight WP.BoltzmannWp WP.Probability Filter
open scoped ENNReal NNReal _root_.Topology

section AllWords

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ} (q : MarkedClass P L)

def Minimum (w : ReferenceUnorientedWord R) : Prop :=
  CuspDefect.projection P 0 w ≠ word P 0 1 ∧
  ∀ u : ReferenceUnorientedWord R,
    CuspDefect.projection P 0 u = CuspDefect.projection P 0 w →
      TightWords.length q u ≤ TightWords.length q w → u = w

theorem positive (hL : L = fun _ => 0) (w : ReferenceUnorientedWord R)
    (h : CuspDefect.projection P 0 w ≠ word P 0 1) :
    0 < TightWords.length q w := by
  apply (cusp_labels q hL w).mp
  obtain ⟨b, hw⟩ := Quot.exists_rep w
  have he : referenceUnorientedWord b = w := hw
  refine ⟨b, he, ?_⟩
  rw [← he] at h
  have hn : (b : PSL2) ≠ 1 := by
    intro hb
    exact h (congrArg (word P 0) (show b = 1 from Subtype.ext hb))
  by_contra ha
  obtain ⟨i, c, m, _, hb⟩ := (P.complete b).mp
    ((parabolic_iff_not_axial_of_deck R.val _ b.property hn).mpr ha)
  apply h
  apply (word_one P 0 b).mpr
  rw [hb]
  exact Subgroup.Normal.conj_mem inferInstance _
    (Subgroup.zpow_mem _ (Subgroup.subset_normalClosure
      (show P.generator i ∈ CuspDefect.freeSet P 0 from ⟨i, Nat.zero_le _, rfl⟩)) m) c

theorem native (p : MarkedClass P (fun _ => 0)) (c : Cycle P) :
    Minimum p c.val ↔ TightNative.Tight p c := by
  rw [TightNative.Tight, TightWords.cycle_length]
  rfl

end AllWords

theorem tight_iff {g n : ℕ}
    (X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0))
    (a : geodesics.Geodesic g 0 n (fun _ => 0) (fun _ => 0) X) :
    geodesics.IsTight a ↔ Minimum
      (marking g (0+n) (Fin.append (fun _ : Fin 0 => 0) (fun _ : Fin n => 0)) X) a.val := by
  let P := actualWPPeripheral g (0+n) (wpSlice_admissible X).1
  let q := marking g (0+n) (Fin.append (fun _ : Fin 0 => 0) (fun _ : Fin n => 0)) X
  have hnull : geodesics.cap a =
      jointTightRegions.cycles.nullClass g 0 n (fun _ => 0) (fun _ => 0) X ↔
      CuspDefect.projection P 0 a.val = word P 0 1 :=
    TightDictionary.cap_iff P a.val (referenceUnorientedWord 1)
  constructor
  · rintro ⟨hn, hm⟩
    have hn' := mt hnull.mpr hn
    refine ⟨hn', ?_⟩
    intro u hu hl
    have hp := positive q (append_zero_lengths 0 n) u (fun hv => hn' (hu.symm.trans hv))
    let c : geodesics.Geodesic g 0 n (fun _ => 0) (fun _ => 0) X := ⟨u, hp⟩
    exact congrArg Subtype.val (hm c ((TightDictionary.cap_iff P u a.val).mpr hu) hl)
  rintro ⟨hn, hm⟩
  refine ⟨mt hnull.mp hn, ?_⟩
  intro b hb hl
  exact Subtype.ext (hm b.val ((TightDictionary.cap_iff P b.val a.val).mp hb) hl)

universe z
variable (A : TightMulticurveTopology.{0, 0, 0, z} jointGeometry jointTightRegions (H₀) geodesics)
    (MI : BuddLionsTightIntegration jointGeometry jointTightRegions (H₀) geodesics A)
    (D : BuddLionsTightGeometry jointGeometry jointTightRegions (H₀) geodesics A)

include MI D in
theorem marked
    (r : ℕ) (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop)
    (a B : ℝ) (ha : 0 < a) (haB : a ≤ B) :
    Tendsto (fun j => ∫⁻ X, (scaledMarkedBadCount geodesics (gs j) r (ns j) a B X : ℝ≥0∞)
      ∂TightConnected.connectedCuspProbability jointGeometry (gs j) (ns j)) atTop (𝓝 0) :=
  TightBad.scaled_marked_bad_count_expectation_tendsto_zero geodesics A MI D r gs ns hgs a B ha haB

include MI D in
theorem spectrum (n : ℕ → ℕ) :
    ∃ QL : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 nonseparatingLengthIntensity QL ∧
      LawConverges (fun g => wpProbability jointGeometry g (n g))
        (fun g => actualScaledTightPointMeasure geodesics g (n g)) QL (fun ξ => ξ) ∧
      ∀ B : ℝ, 0 ≤ B → Tendsto (fun g => wpProbability jointGeometry g (n g)
        {X | actualTightPrefixGood geodesics A g (n g) B X}) atTop (𝓝 1) :=
  TightSpectrum.tight_length_spectrum geodesics A MI D TightGeometry.borel n

include MI D in
theorem boltzmann (μs : ℕ → ℝ) (hμs : ∀ g, μs g ∈ Ico (0 : ℝ) muCritical) :
    (∃ QL : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 nonseparatingLengthIntensity QL ∧
      LawConverges (fun g => wpMixture jointGeometry g (parameter (μs g)))
        (fun g => physicalPointMeasure geodesics g (μs g) (hμs g)) QL (fun ξ => ξ)) ∧
    (∀ μ : ℝ, ∀ hμ : μ ∈ Ico (0 : ℝ) muCritical, Tendsto μs atTop (𝓝 μ) →
      letI := dilatedTightIntensity_locallyFinite (physicalScale μ) (physicalScale_pos μ hμ)
      ∃ QL : ProbabilityMeasure (PointMeasure ℝ≥0),
        IsPoissonPointProcessLaw ℝ≥0 (dilatedTightIntensity (physicalScale μ)) QL ∧
        LawConverges (fun g => wpMixture jointGeometry g (parameter (μs g)))
          (fun g => actualLengthPointMeasure geodesics g 1 (by norm_num)) QL (fun ξ => ξ)) :=
  TightSpectrum.tight_boltzmann geodesics A MI D TightGeometry.borel μs hμs

end WP.V5.GenuineChildCut.TightPointLaw
end
