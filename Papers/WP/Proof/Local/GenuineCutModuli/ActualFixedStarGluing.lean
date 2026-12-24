import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPRestriction
import Papers.WP.Proof.Local.GenuineCutModuli.ActualStarFixedComplement
import Papers.WP.Proof.Local.GenuineCutModuli.ActualAllWPRelativeOrbitLaws

/-! Genuine fixed-length gluing, the original measured cover and all conditional orbit laws. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.LiteralCutTransplant

open WP.RandomGeometry WP.V5.GenuineChildCut WP.V5.SourceCuspLabels
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CosetUnfolding WP.V5.Local.CutNielsen WP.V5.Local.CutTree
open WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.Stage1.TrueCutRecording WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

universe u v w z


open WP.V5.Local.CoreEndsDictionary
variable {Ψ : PsiTheory} (I : IntersectionRealization.{0} Ψ)
  (hI : ∀ (g n : ℕ) (L : Fin n → ℝ), Stable g n → (∀ i, 0 ≤ L i) →
    let D := I.classes g n
    (actualWPModuliMeasure g n L univ).toReal =
      D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ dimension g n) /
        (dimension g n).factorial)

local notation "W₀" => actualCanonicalPositiveWPSource I hI
local notation "T₀" => actualCanonicalWPMulticurveTopology I hI
local notation "AC" => actual_canonical_WP_ambient_curve_compatibility I hI
local notation "A" => actualWPAmbientRealizationOfCohomologicalComparison I hI
local notation "H" => actualHyperbolicCurveGeometryOfCohomologicalComparison I hI

local notation "G₀" => actualWeilPeterssonGeometryOfCohomologicalComparison I hI
local notation "J₀" => actualCanonicalWPCuts I hI

variable {g n k : ℕ} (o : PantsStarOrbit (actualCanonicalWPMulticurveTopology I hI) g n k)
  (hg : 2 ≤ g)
local notation "hs" => (show Stable g n by have := hg; unfold Stable; omega)
local notation "hc" => (AC).complete_domain
local notation "D₀" => (T₀).cut o.val
local notation "β₀" => actualCanonicalWPWindowCuspLabels I hI g n hs
local notation "S₀" => (W₀).typeData g n hs
local notation "WPPoint" w:max => ActualPoint (A) (hc) (β₀) (D₀) w

open WP.V5.Critical.DisjointPants WP.V5.Stage1.MovingEdgeBoundaryCost
open WP.V5.Stage1.TrueCutExpectation WP.V5.Stage1.OriginalIntersections

set_option maxHeartbeats 3000000 in
-- One simultaneous choice links both original readouts and every measurable counting test.
open Classical in
theorem actual_wp_fixed_star_gluing
    (Slices : ClassicalBorderedSlices (W₀)) (hr : 1 ≤ k) (hn : 2 * k ≤ n) :
    let D := (T₀).cut o.val
    let st := (T₀).cut_stable o.val
    let S := S₀
    let P := S.referencePeripheral
    ∃ (F : PhysicalMarkedPantsFN (AC) (W₀) (k := k) (n := n) hg)
      (chart : MarkedClass P ≃ᵐ PositiveLengths k × ((Fin k → ℝ) × CutFNPositiveChildren D))
      (e : ∀ x : PositiveOldLengths k,
        PieceTuple (G := G₀) D x.val ≃ᵐ (G₀).Moduli g (n - k) (markedComplementLengths hn x)),
      let a := fun i => F.pants.axis (F.slots i)
      let b := fun i => (a i).deck
      let place := fun (x : PositiveLengths k) (t : Fin k → ℝ)
          (y : (G₀).Moduli g (n - k) (markedComplementLengths hn x)) =>
        chart.symm (x,t,jointTwistCoordinates (W₀) Slices D st x ((e x).symm y))
      IsSimpleCut S.reference.val a ∧
      (∀ x, labelledComplementMap (W₀) Slices o hg hn x (e x)) ∧
      ∃ glue : ∀ x : PositiveOldLengths k, MarkedTwists x →
          (G₀).Moduli g (n - k) (markedComplementLengths hn x) → FixedBorderPantsPoint o,
      (∀ x t y, ReadsPhysicalMarkedPantsFN (AC) (W₀) o hg F x t (glue x t y)) ∧
      (∀ x t y, ReadsFixedWPComplement (AC) (J₀) (W₀) Slices o hg hn x y (glue x t y)) ∧
      (∀ x (t : MarkedTwists x) y, Measurable (fun z => place x t.val z) ∧
        ∃ (W : ℝ) (p : WPPoint W)
          (U : OriginalMarkedWindowTransport (A) (hc) (W₀) hs (β₀) D W p a),
          FN.toMarkedClass U.marked = place x t.val y ∧
          S.moduli (FN.toUnmarkedClass U.marked) = p.1 ∧
          glue x t y = ⟨p.1,((A).primitiveEquiv g n p.1).symm ∘ p.2.val.val,
            (actual_canonical_WP_window_descriptor_iff_orbit I hI hs o.val p.1 p.2.val).mp
              p.2.property⟩) ∧
      (∀ x t {ν : ℕ} (c : (T₀).Orbit g (n - k) ν) (b : ℝ),
        Measurable (fun y => fixedBorderOrbitSimplexCount (AC) (J₀) o hn (glue x t y) c b) ∧
        (0 ≤ b → (∫⁻ y, fixedBorderOrbitSimplexCount (AC) (J₀) o hn (glue x t y) c b
          ∂markedComplementWP hn x) =
          conditionalComplementOrbitIntegral (T₀) c (show k ≤ n - k by omega) x.val b)) ∧
      ∀ f : ReferenceOrderedCutCover S b → ℝ≥0∞, Measurable f →
        (∫⁻ z, f z ∂referenceOrderedCutWP S b) =
          ∫⁻ z : Fin k → ℝ, if hz : ∀ i, 0 < z i then
            let x : PositiveOldLengths k := ⟨z,hz⟩
            (∏ i, ENNReal.ofReal (z i)) *
              ∫⁻ t, (if t ∈ markedTwistBox x then
                ∫⁻ y : (G₀).Moduli g (n - k) (markedComplementLengths hn x),
                  f (markedToReferenceOrderedCutCover S b (place x t y))
                    ∂(G₀).wpMeasure g (n - k) (markedComplementLengths hn x)
                else 0) ∂markedTwistProbability x
          else 0 := by
  classical
  obtain ⟨F,chart,e,ha,he,hp,hi⟩ := actual_star_physical_cover I hI o hg Slices hr hn
  choose W p U hu hq hag hpiece using fun x t y => (hp x t y).2
  choose glue hg' hF using hpiece
  have hc' : ∀ x t y,
      ReadsFixedWPComplement (AC) (J₀) (W₀) Slices o hg hn x y (glue x t y) := by
    intro x t y
    rw [hg']
    exact actual_star_reads_fixed_complement I hI o hg Slices hn x (e x) (he x) y (p x t y)
      (hag x t y)
  refine ⟨F,chart,e,ha,he,glue,hF,hc',?_,?_,hi⟩
  · exact fun x t y => ⟨(hp x t y).1,W x t y,p x t y,U x t y,hu x t y,hq x t y,hg' x t y⟩
  · intro x t ν c b
    exact canonical_wp_all_relative_orbit_laws I hI Slices o hg hn
      (actualCanonicalWPRestriction I hI) hr x (glue x t) (hc' x t) c b

end WP.V5.Stage1.LiteralCutTransplant
