import Papers.WP.Proof.Local.GenuineCutModuli.ActualStarCampbell

/-! From every actual tuple to the normalized twists and the same physical WP complement. -/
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

open WP.V5.Local.BasedCarrier
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I hI
local notation "M₀" => MarkedClass (S₀).referencePeripheral
local notation "point[" p "]" =>
  (⟨(p).1,((A).primitiveEquiv g n (p).1).symm ∘ (p).2.val.val,
    (actual_canonical_WP_window_descriptor_iff_orbit I hI hs o.val (p).1 (p).2.val).mp
      (p).2.property⟩ : FixedBorderPantsPoint o)

open WP.V5.Critical.DisjointPants WP.V5.Stage1.MovingEdgeBoundaryCost
open WP.V5.Stage1.TrueCutExpectation WP.V5.Stage1.OriginalIntersections

local notation "Ω[" X "]" =>
  {κ : Fin k → (H).Primitive g n X // (T₀).orbitMem o.val X κ}

set_option maxHeartbeats 3000000 in
-- Disintegrate each Borel test on the ordered cover against the untruncated parent sum.
open Classical in
theorem actual_star_campbell_disintegration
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
      ∃ chartPoint : MarkedClass P → FixedBorderPantsPoint o,
      let glue := fun (x : PositiveOldLengths k) (t : MarkedTwists x) y =>
        chartPoint (place x t.val y)
      (∀ l, MarkedCuffBorelReadout (AC) (B0 := B₀) o hg chartPoint l) ∧
      (∀ z, ∃ (w : ℝ) (p : WPPoint w)
          (U : OriginalMarkedWindowTransport (A) (hc) (W₀) hs (β₀) D w p a),
        FN.toMarkedClass U.marked = z ∧ p.1 = S.q z ∧ chartPoint z = point[p]) ∧
      (∀ ρ : FN.MarkedRepresentation P,
        let q := chartPoint (FN.toMarkedClass ρ)
        S.moduli (FN.toUnmarkedClass ρ) = q.1 ∧
        ∃ d : PSL2, ∀ i, SameBoundaryDeckClass ((A).model g n q.1).surface
          (((A).model g n q.1).curves.representative
            ((A).primitiveEquiv g n q.1 (q.2.val i))).deck.val
          (d * ρ.val.hom (a i).deck * d⁻¹)) ∧
      (∀ x t y, ReadsPhysicalMarkedPantsFN (AC) (W₀) o hg F x t (glue x t y)) ∧
      (∀ x t y, ReadsFixedWPComplement (AC) (J₀) (W₀) Slices o hg hn x y (glue x t y)) ∧
      (∀ x (t : MarkedTwists x), Measurable (fun y => place x t.val y)) ∧
      (∀ x (t : MarkedTwists x) (S R : ℝ)
          (l : ∀ X : (G₀).Moduli g n (fun _ => 0), SL2Lift (sourceDeck ((A).model g n X).surface)),
        (∀ i, x.val i ≤ S) →
        MeasurableSet {y | ∃ h, starOriginalRejection I hI o hg (glue x t y) S R
          (l (glue x t y).1) h}) ∧
      (∀ x t {ν : ℕ} (c : (T₀).Orbit g (n - k) ν) (b : ℝ),
        Measurable (fun y => fixedBorderOrbitSimplexCount (AC) (J₀) o hn (glue x t y) c b) ∧
        (0 ≤ b → (∫⁻ y, fixedBorderOrbitSimplexCount (AC) (J₀) o hn (glue x t y) c b
          ∂markedComplementWP hn x) =
          conditionalComplementOrbitIntegral (T₀) c (show k ≤ n - k by omega) x.val b)) ∧
      ∃ π : FixedBorderPantsPoint o → ReferenceOrderedCutCover S b,
      (∀ q, ∃ (v : ℝ) (r : WPPoint v)
          (V : OriginalMarkedWindowTransport (A) (hc) (W₀) hs (β₀) (D₀) v r a),
        q = point[r] ∧ π q = markedToReferenceOrderedCutCover S b (FN.toMarkedClass V.marked)) ∧
      ∀ f : ReferenceOrderedCutCover S b → ℝ≥0∞, Measurable f →
        Measurable (fun X => ∑' κ : Ω[X], f (π ⟨X,κ⟩)) ∧
        (∫⁻ X, ∑' κ : Ω[X], f (π ⟨X,κ⟩) ∂(G₀).wpMeasure g n (fun _ => 0)) =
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
  obtain ⟨F,chart,e,ha,he,cp,hB,hU,hSound,hF,hC,hm,hBad,hRel,hInt⟩ :=
    actual_wp_borel_fixed_gluing I hI o hg Slices hr hn
  let z₀ : M₀ := F.fn.chart.symm ⟨(fun _ => 1,fun _ => 0),fun _ => zero_lt_one⟩
  obtain ⟨w,p,U,_⟩ := hU z₀
  obtain ⟨π,hπ,hSum⟩ := actual_star_cover_campbell I hI o hg _ ha p U
  refine ⟨F,chart,e,ha,he,cp,hB,hU,hSound,hF,hC,hm,hBad,hRel,π,hπ,?_⟩
  intro f hf
  exact ⟨(hSum f hf).1,(hSum f hf).2.trans (hInt f hf)⟩

end WP.V5.Stage1.LiteralCutTransplant
