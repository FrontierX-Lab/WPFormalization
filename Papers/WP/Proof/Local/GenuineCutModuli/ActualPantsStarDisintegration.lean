import Papers.WP.Proof.Local.GenuineCutModuli.ActualGluedOrderedCover
import Papers.WP.Proof.Local.ActualSourceCuspLabels
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeFixedBorderClassical

/-! The physical star cover disintegrates with the original normalized twist law. -/
noncomputable section
set_option autoImplicit false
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

open Classical in
/-- No independence of twists is assumed. The density cancels exactly one Jacobian. -/
theorem physical_twist_box_eq_original {r : ℕ} (x : PositiveOldLengths r)
    (F : (Fin r → ℝ) → ℝ≥0∞) :
    (∫⁻ t in physicalTwistBox x, F t) =
      (∏ i, ENNReal.ofReal (x.val i)) *
        ∫⁻ t, (if t ∈ markedTwistBox x then F t else 0) ∂markedTwistProbability x := by
  have he : physicalTwistBox x = markedTwistBox x := by
    ext t
    exact mem_physicalTwistBox x t
  have hB : MeasurableSet (markedTwistBox x) := by
    rw [←he,physicalTwistBox]
    exact MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico
  rw [he,markedTwistProbability,lintegral_smul_measure,smul_eq_mul,←mul_assoc,
    ENNReal.mul_inv_cancel
      (Finset.prod_ne_zero_iff.mpr (fun i _ => (ENNReal.ofReal_pos.2 (x.property i)).ne'))
      (ENNReal.prod_ne_top (fun i _ => ENNReal.ofReal_ne_top)),one_mul]
  exact lintegral_congr_ae ((ae_restrict_mem hB).mono fun t ht => (ite_eq_left ht).symm)

set_option maxHeartbeats 1300000 in
-- Instantiate the quotient and the original source with identical label types.
open Classical in
/-- Every actual labelled pants star admits one adapted physical chart and
a uniform twist disintegration for all measurable decorated tests. -/
theorem exists_pants_star_physical_disintegration
    {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {Ambient : AmbientRealization H}
    {T : MulticurveTopology.{u, v, w, z} G H}
    (AC : AmbientCurveCompatibility Ambient T) {SB : SourceBundle Ambient AC.complete_domain}
    (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
    {g n r : ℕ} (o : PantsStarOrbit T g n r) (hg : 2 ≤ g) (hr : 1 ≤ r) :
    let hc := AC.complete_domain
    let D := T.cut o.val
    let st := T.cut_stable o.val
    let hs : Stable g n := by unfold Stable; omega
    let S := W₀.typeData g n hs
    let P := S.referencePeripheral
    let R := S.reference
    ∃ (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (Ambient.model g n X).surface).group)
      (F : PhysicalMarkedPantsFN AC W₀ (k:=r) (n:=n) hg)
      (chart : MarkedClass P ≃ᵐ PositiveLengths r × ((Fin r → ℝ) × CutFNPositiveChildren D)),
      let kept := F.slots
      let a := fun i => F.pants.axis (kept i)
      let coord := F.fn.chart
      let b := fun i => (a i).deck
      let place := fun (x : PositiveLengths r) (t : Fin r → ℝ) (y : PieceTuple (G := G) D x.val) =>
        chart.symm (x,t,jointTwistCoordinates W₀ Slices D st x y)
      SourceLabelsAgree Ambient hc β W₀ hs ∧ IsSimpleCut R.val a ∧
      (∀ x t y, Measurable (fun z => place x t z) ∧
        (∀ i, (coord (place x t y)).val.1 (kept i) = x.val i) ∧
        (∀ i, (coord (place x t y)).val.2 (kept i) = t i) ∧
        ∃ (W : ℝ) (p : ActualPoint Ambient hc β D W)
          (U : OriginalMarkedWindowTransport Ambient hc W₀ hs β D W p a),
          FN.toMarkedClass U.marked = place x t y ∧
          S.moduli (FN.toUnmarkedClass U.marked) = p.1 ∧
          ActualMarkedWindowPieceAgreement Ambient hc W₀ Slices β D st W p ⟨x,y⟩) ∧
      ∀ f : ReferenceOrderedCutCover S b → ℝ≥0∞, Measurable f →
        (∫⁻ z, f z ∂referenceOrderedCutWP S b) =
          ∫⁻ x : PositiveOldLengths r, ((∏ i, ENNReal.ofReal (x.val i)) *
            ∫⁻ t, (if t ∈ markedTwistBox x then
              ∫⁻ y : PieceTuple (G := G) D x.val,
                f (markedToReferenceOrderedCutCover S b (place x t y)) ∂pieceWP (G := G) D x.val
              else 0) ∂markedTwistProbability x) ∂positiveLengthMeasure := by
  let hs : Stable g n := by unfold Stable; omega
  obtain ⟨β,hβ⟩ := exists_actual_source_cusp_labels Ambient AC.complete_domain W₀ g n hs
  obtain ⟨E,B₀,kept,chart,ha,hPhysical,hInt⟩ :=
    exists_glued_ordered_cover_disintegration Ambient AC.complete_domain W₀ Slices (T.cut o.val)
      (T.cut_stable o.val) hs ⟨0,hr⟩ β hβ (T.cut_connected o.val) (T.cut_euler o.val)
  refine ⟨β,⟨E,B₀,kept⟩,chart,hβ,ha,hPhysical,?_⟩
  intro f hf
  have hI := (pantsOrbitLabelIso T o).orientationStabilizerIndex_eq
  rw [pantsCutGraph_orientation_index _ _ _ _ (by omega)] at hI
  have h := hInt f hf
  rw [←hI,Nat.cast_one,inv_one,one_mul] at h
  refine h.trans (lintegral_congr fun x => ?_)
  exact physical_twist_box_eq_original x _

end WP.V5.Stage1.LiteralCutTransplant
