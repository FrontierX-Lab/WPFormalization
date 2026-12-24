import Papers.WP.Proof.Local.GenuineCutModuli.ActualBorelStarRejection
import Papers.WP.Proof.Local.GenuineCutModuli.ActualFixedStarGluing

/-! Identical physical and measured readouts, now with a Borel original rejection event. -/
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

set_option maxHeartbeats 3000000 in
-- One simultaneous choice links both original readouts and every measurable counting test.
open Classical in
theorem actual_wp_borel_fixed_gluing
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
  obtain ⟨β,F,chart,e,hβ,ha,he,width,p,U,hp,hM,hData,hInt⟩ :=
    exists_borel_complement_disintegration (AC) (W₀) Slices o hg hr hn
      (fun hst => actual_wp_original_borel_marking I hI hst)
  have hβ' := original_star_window_labels I hI hg β hβ
  subst β
  let a := fun i => F.pants.axis (F.slots i)
  let cp : M₀ → FixedBorderPantsPoint o := fun z => point[p z]
  let place := fun (x : PositiveOldLengths k) (t : Fin k → ℝ)
      (y : (G₀).Moduli g (n - k) (markedComplementLengths hn x)) =>
    chart.symm (x,t,jointTwistCoordinates (W₀) Slices (D₀) ((T₀).cut_stable o.val)
      x ((e x).symm y))
  let glue := fun (x : PositiveOldLengths k) (t : MarkedTwists x) y => cp (place x t.val y)
  have hB := original_window_point_borel I hI o hg a width p U hp hM
  have hC : ∀ x t y,
      ReadsFixedWPComplement (AC) (J₀) (W₀) Slices o hg hn x y (glue x t y) := by
    intro x t y
    exact actual_star_reads_fixed_complement I hI o hg Slices hn x (e x) (he x) y
      (p (place x t.val y)) (hData x t.val y).2.2.2
  have hF : ∀ x t y, ReadsPhysicalMarkedPantsFN (AC) (W₀) o hg F x t (glue x t y) := by
    intro x t y
    let z := place x t.val y
    obtain ⟨_,hl,ht,hW⟩ := hData x t.val y
    have hu := (hp z).1
    have hq : (S₀).moduli (FN.toUnmarkedClass (U z).marked) = (p z).1 :=
      (congrArg (S₀).q hu).trans (hp z).2.symm
    obtain ⟨q,_,hq',hh⟩ := original_star_window_physical I hI o hg F x t (p z) (U z) hW.choose
      (fun i => by rw [hu]; exact hl i) (fun i => by rw [hu]; exact ht i) hq
    subst q
    exact hh
  have hm (x : PositiveOldLengths k) (t : MarkedTwists x) : Measurable (place x t.val) :=
    chart.symm.measurable.comp (measurable_const.prodMk
      (measurable_const.prodMk ((jointTwistCoordinates_spec (W₀) Slices (D₀)
        ((T₀).cut_stable o.val) x).1.comp (e x).symm.measurable)))
  refine ⟨F,chart,e,ha,he,cp,hB,
    fun z => ⟨width z,p z,U z,(hp z).1,(hp z).2,rfl⟩,
    actual_star_marked_point_sound I hI o hg a width p U hp,
    hF,hC,hm,?_,?_,?_⟩
  · intro x t S R l hS
    have hx (y) (i) : (H).length ((glue x t y).2.val i) ≤ S :=
      ((hF x t y).1 i).trans_le (hS i)
    have heq : {y | ∃ h, starOriginalRejection I hI o hg (glue x t y) S R (l (glue x t y).1) h} =
        {y | starOriginalRejection I hI o hg (glue x t y) S R (l (glue x t y).1) (hx y)} := by
      ext y
      exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨hx y,h⟩⟩
    rw [heq]
    exact actual_star_rejection_measurable I hI o hg cp l (hB l) (place x t.val) (hm x t) S R hx
  · intro x t ν c b
    exact canonical_wp_all_relative_orbit_laws I hI Slices o hg hn
      (actualCanonicalWPRestriction I hI) hr x (glue x t) (hC x t) c b
  · intro f hf
    exact (hInt f hf).trans (integral_original_length_extension _)

end WP.V5.Stage1.LiteralCutTransplant
