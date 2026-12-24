import Papers.WP.Proof.Local.GenuineCutModuli.ActualStarWindowPoint

/-! Simultaneous physical readout of every star sample and the original cover integral. -/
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

open Classical in
theorem integral_original_length_extension {r : ℕ} (f : PositiveOldLengths r → ℝ≥0∞) :
    (∫⁻ s, f s ∂positiveLengthMeasure) =
      ∫⁻ x : Fin r → ℝ, if h : ∀ i, 0 < x i then f ⟨x,h⟩ else 0 := by
  let L : Set (Fin r → ℝ) := {x | ∀ i, 0 < x i}
  have hL : MeasurableSet L := by
    rw [show L = ⋂ i : Fin r, {x : Fin r → ℝ | 0 < x i} by ext x; simp [L]]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  let F (x : Fin r → ℝ) := if h : ∀ i, 0 < x i then f ⟨x,h⟩ else 0
  have he (s : PositiveOldLengths r) : f s = F s.val := by
    simp only [F,dite_eq_left s.property]
  have hi : L.indicator F = F := by
    funext x
    by_cases h : x ∈ L
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h]
      change ¬ ∀ i, 0 < x i at h
      simp only [F,dite_eq_right h]
  calc
    _ = ∫⁻ s : PositiveOldLengths r, F s.val ∂positiveLengthMeasure := lintegral_congr he
    _ = ∫⁻ x in L, F x := lintegral_subtype_comap hL F
    _ = _ := by rw [← lintegral_indicator hL,hi]

set_option maxHeartbeats 1700000 in
-- Simultaneous use of both original marked representations in the same actual model.
open Classical in
theorem actual_star_physical_cover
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
      (∀ x (t : MarkedTwists x) y, Measurable (fun z => place x t.val z) ∧
        ∃ (W : ℝ) (p : WPPoint W)
          (U : OriginalMarkedWindowTransport (A) (hc) (W₀) hs (β₀) D W p a),
          FN.toMarkedClass U.marked = place x t.val y ∧
          S.moduli (FN.toUnmarkedClass U.marked) = p.1 ∧
          ActualMarkedWindowPieceAgreement (A) (hc) (W₀) Slices (β₀) D st W p ⟨x,(e x).symm y⟩ ∧
          ∃ q : FixedBorderPantsPoint o,
            q = ⟨p.1,((A).primitiveEquiv g n p.1).symm ∘ p.2.val.val,
              (actual_canonical_WP_window_descriptor_iff_orbit I hI hs o.val p.1 p.2.val).mp
                p.2.property⟩ ∧
            ReadsPhysicalMarkedPantsFN (AC) (W₀) o hg F x t q) ∧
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
  obtain ⟨β,F,chart,e,hβ,ha,he,hGlue,hInt⟩ :=
    exists_labelled_complement_disintegration (AC) (W₀) Slices o hg hr hn
  have hb := original_star_window_labels I hI hg β hβ
  subst β
  refine ⟨F,chart,e,ha,he,?_,?_⟩
  · intro x t y
    obtain ⟨hm,hl,ht,W,p,U,hu,hp,hPiece⟩ := hGlue x t.val y
    obtain ⟨q,_,hq,hRead⟩ := original_star_window_physical I hI o hg F x t p U hPiece.choose
      (fun i => by rw [hu]; exact hl i) (fun i => by rw [hu]; exact ht i) hp
    exact ⟨hm,W,p,U,hu,hp,hPiece,q,hq,hRead⟩
  · intro f hf
    exact (hInt f hf).trans (integral_original_length_extension _)

end WP.V5.Stage1.LiteralCutTransplant
