import Papers.WP.Proof.Local.GenuineCutModuli.ActualLabelledCentralWP

/-! The measured physical gluing on the very same normalized complement and twist slices. -/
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


open WP.V5.Critical.DisjointPants WP.V5.Stage1.MovingEdgeBoundaryCost
open WP.V5.Stage1.TrueCutExpectation
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {Ambient : AmbientRealization H}
  {hc : CompleteAmbient Ambient} {SB : SourceBundle Ambient hc}
  (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W)
  {g n : ℕ}

variable {T : MulticurveTopology.{u, v, w, z} G H}
  {r : ℕ} (o : PantsStarOrbit T g n r) (hg : 2 ≤ g) (hn : 2 * r ≤ n) (x : PositiveOldLengths r)

local notation "D" => T.cut o.val
local notation "c₀" => (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (r+1))
local notation "LL" => (D).boundaryLengths x.val c₀
local notation "M₀" => markedComplementLengths hn x
local notation "sc" => T.cut_stable o.val c₀

/-- The measured complement has the same core group and prescribed boundary names. -/
def labelledComplementMap (e : PieceTuple (G := G) (D) x.val ≃ᵐ G.Moduli g (n - r) M₀) : Prop :=
    let sr' : Stable g (n - r) := by unfold Stable; omega
    let U := W.typeData _ _ sc
    let V := W.typeData _ _ sr'
    let hm := activeBoundaryLengths_nonneg (show r ≤ n - r by omega) x.val
      (fun i => (x.property i).le)
    MeasurePreserving e (pieceWP (G := G) (D) x.val) (G.wpMeasure g (n - r) M₀) ∧
    ∀ (y : PieceTuple (G := G) (D) x.val)
      (ρ : BorderedWP.MarkedRepresentation U.referencePeripheral LL),
      (J.typeSource _ _ sc).toOriginal _ (cutLengthFace (D) x c₀).nonnegative
        (BorderedWP.toModuli ρ) = y c₀ →
      ∃ (τ : BorderedWP.MarkedRepresentation V.referencePeripheral M₀)
        (d : Deck V.reference.val ≃* Deck U.reference.val),
        (J.typeSource _ _ sr').toOriginal M₀ hm (BorderedWP.toModuli τ) = e y ∧
        (BorderedWP.markedImage τ).val.group = (BorderedWP.markedImage ρ).val.group ∧
        (∀ u, τ.val.hom u = ρ.val.hom (d u)) ∧
        ∀ i, pslConjugateOrInverse
          (U.referencePeripheral.generator (pantsStarActualComplementLabels T o hn i))
          (d (V.referencePeripheral.generator i))

end WP.V5.Stage1.LiteralCutTransplant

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

set_option maxHeartbeats 800000 in
-- Instantiate the quotient and the original source with identical label types.
open Classical in
/-- Every actual labelled pants star admits one adapted physical chart and
a uniform twist disintegration for all measurable decorated tests. -/
theorem exists_labelled_complement_disintegration
    {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {Ambient : AmbientRealization H}
    {T : MulticurveTopology.{u, v, w, z} G H}
    (AC : AmbientCurveCompatibility Ambient T) {SB : SourceBundle Ambient AC.complete_domain}
    (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
    {g n r : ℕ} (o : PantsStarOrbit T g n r) (hg : 2 ≤ g) (hr : 1 ≤ r) (hn : 2 * r ≤ n) :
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
      (chart : MarkedClass P ≃ᵐ PositiveLengths r × ((Fin r → ℝ) × CutFNPositiveChildren D))
      (e : ∀ x : PositiveOldLengths r,
        PieceTuple (G := G) D x.val ≃ᵐ G.Moduli g (n - r) (markedComplementLengths hn x)),
      let kept := F.slots
      let a := fun i => F.pants.axis (kept i)
      let coord := F.fn.chart
      let b := fun i => (a i).deck
      let place := fun (x : PositiveLengths r) (t : Fin r → ℝ)
          (y : G.Moduli g (n - r) (markedComplementLengths hn x)) =>
        chart.symm (x,t,jointTwistCoordinates W₀ Slices D st x ((e x).symm y))
      SourceLabelsAgree Ambient hc β W₀ hs ∧ IsSimpleCut R.val a ∧
      (∀ x, labelledComplementMap W₀ Slices o hg hn x (e x)) ∧
      (∀ x t y, Measurable (fun z => place x t z) ∧
        (∀ i, (coord (place x t y)).val.1 (kept i) = x.val i) ∧
        (∀ i, (coord (place x t y)).val.2 (kept i) = t i) ∧
        ∃ (W : ℝ) (p : ActualPoint Ambient hc β D W)
          (U : OriginalMarkedWindowTransport Ambient hc W₀ hs β D W p a),
          FN.toMarkedClass U.marked = place x t y ∧
          S.moduli (FN.toUnmarkedClass U.marked) = p.1 ∧
          ActualMarkedWindowPieceAgreement Ambient hc W₀ Slices β D st W p ⟨x,(e x).symm y⟩) ∧
      ∀ f : ReferenceOrderedCutCover S b → ℝ≥0∞, Measurable f →
        (∫⁻ z, f z ∂referenceOrderedCutWP S b) =
          ∫⁻ x : PositiveOldLengths r, ((∏ i, ENNReal.ofReal (x.val i)) *
            ∫⁻ t, (if t ∈ markedTwistBox x then
              ∫⁻ y : G.Moduli g (n - r) (markedComplementLengths hn x),
                f (markedToReferenceOrderedCutCover S b (place x t y)) ∂G.wpMeasure g
                  (n - r) (markedComplementLengths hn x)
              else 0) ∂markedTwistProbability x) ∂positiveLengthMeasure := by
  classical
  obtain ⟨β,F,chart,hβ,ha,hPhysical,hInt⟩ :=
    exists_pants_star_physical_disintegration AC W₀ Slices o hg hr
  have maps (x : PositiveOldLengths r) :
      ∃ e, labelledComplementMap W₀ Slices o hg hn x e :=
    original_star_wp_equivalence W₀ Slices o hg hn x
  let e (x : PositiveOldLengths r) := (maps x).choose
  have he (x : PositiveOldLengths r) : labelledComplementMap W₀ Slices o hg hn x (e x) :=
    (maps x).choose_spec
  refine ⟨β,F,chart,e,hβ,ha,he,?_,?_⟩
  · intro x t y
    obtain ⟨hm,h⟩ := hPhysical x t ((e x).symm y)
    exact ⟨hm.comp (e x).symm.measurable,h⟩
  intro f hf
  refine (hInt f hf).trans (lintegral_congr fun x => ?_)
  refine congrArg (fun z : ℝ≥0∞ => (∏ i, ENNReal.ofReal (x.val i)) * z) ?_
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ markedTwistBox x
  · rw [ite_eq_left ht,ite_eq_left ht]
    let S := W₀.typeData g n (by unfold Stable; omega)
    let b := fun i => (F.pants.axis (F.slots i)).deck
    let m (y : PieceTuple (G := G) (T.cut o.val) x.val) :=
      chart.symm (x,t,jointTwistCoordinates W₀ Slices (T.cut o.val) (T.cut_stable o.val) x y)
    have hm : Measurable m := chart.symm.measurable.comp (measurable_const.prodMk
      (measurable_const.prodMk (jointTwistCoordinates_spec W₀ Slices (T.cut o.val)
        (T.cut_stable o.val) x).1))
    have hq := (measurable_markedToReferenceOrderedCutCover S b).comp hm
    exact ((((he x).1).symm (e x)).lintegral_comp (hf.comp hq)).symm
  · rw [ite_eq_right ht,ite_eq_right ht]

end WP.V5.Stage1.LiteralCutTransplant
