import Papers.WP.Proof.Local.GenuineCutModuli.ActualBorelGluingCover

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


set_option maxHeartbeats 1800000 in
-- Instantiate the quotient and the original source with identical label types.
open Classical in
/-- Every actual labelled pants star admits one adapted physical chart and
a uniform twist disintegration for all measurable decorated tests. -/
theorem exists_borel_complement_disintegration
    {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {Ambient : AmbientRealization H}
    {T : MulticurveTopology.{u, v, w, z} G H}
    (AC : AmbientCurveCompatibility Ambient T) {SB : SourceBundle Ambient AC.complete_domain}
    (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
    {g n r : ℕ} (o : PantsStarOrbit T g n r) (hg : 2 ≤ g) (hr : 1 ≤ r) (hn : 2 * r ≤ n)
    (hBase : ∀ hst : Stable g n, ∃ σ : G.Moduli g n (fun _ => 0) →
        FN.MarkedRepresentation (W₀.typeData g n hst).referencePeripheral,
      Measurable σ ∧ ∀ q, (W₀.typeData g n hst).moduli (FN.toUnmarkedClass (σ q)) = q ∧
        ∃ d : Deck (W₀.typeData g n hst).reference.val ≃* Deck (SB.group g n hst q),
          (∀ u, (d u : PSL2) = (σ q).val.hom u) ∧
          ∀ j, d ((W₀.typeData g n hst).referencePeripheral.generator j) =
            ((W₀.typeData g n hst).sourceCusps q).peripheral.generator j) :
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
      ∃ (width : MarkedClass P → ℝ)
        (p : ∀ z, ActualPoint Ambient hc β D (width z))
        (U : ∀ z, OriginalMarkedWindowTransport Ambient hc W₀ hs β D (width z) (p z) a),
      (∀ z, FN.toMarkedClass (U z).marked = z ∧ (p z).1 = S.q z) ∧
      (∀ i, Measurable (fun z => ((U z).axes i).deck.val)) ∧
      (∀ x t y, Measurable (fun z => place x t z) ∧
        (∀ i, (coord (place x t y)).val.1 (kept i) = x.val i) ∧
        (∀ i, (coord (place x t y)).val.2 (kept i) = t i) ∧
        ActualMarkedWindowPieceAgreement Ambient hc W₀ Slices β D st
          (width (place x t y)) (p (place x t y)) ⟨x,(e x).symm y⟩) ∧
      ∀ f : ReferenceOrderedCutCover S b → ℝ≥0∞, Measurable f →
        (∫⁻ z, f z ∂referenceOrderedCutWP S b) =
          ∫⁻ x : PositiveOldLengths r, ((∏ i, ENNReal.ofReal (x.val i)) *
            ∫⁻ t, (if t ∈ markedTwistBox x then
              ∫⁻ y : G.Moduli g (n - r) (markedComplementLengths hn x),
                f (markedToReferenceOrderedCutCover S b (place x t y)) ∂G.wpMeasure g
                  (n - r) (markedComplementLengths hn x)
              else 0) ∂markedTwistProbability x) ∂positiveLengthMeasure := by
  classical
  let hs : Stable g n := by unfold Stable; omega
  obtain ⟨β,hβ⟩ := exists_actual_source_cusp_labels Ambient AC.complete_domain W₀ g n hs
  obtain ⟨E,B₀,kept,chart,ha,width,p,U,hp,hM,hPhysical,hInt⟩ :=
    exists_borel_glued_ordered_cover Ambient AC.complete_domain W₀ Slices (T.cut o.val)
      (T.cut_stable o.val) hs ⟨0,hr⟩ β hβ (hBase hs) (T.cut_connected o.val) (T.cut_euler o.val)
  let F : PhysicalMarkedPantsFN AC W₀ (k := r) (n := n) hg := ⟨E,B₀,kept⟩
  have maps (x : PositiveOldLengths r) :
      ∃ e, labelledComplementMap W₀ Slices o hg hn x e :=
    original_star_wp_equivalence W₀ Slices o hg hn x
  let e (x : PositiveOldLengths r) := (maps x).choose
  have he (x : PositiveOldLengths r) : labelledComplementMap W₀ Slices o hg hn x (e x) :=
    (maps x).choose_spec
  refine ⟨β,F,chart,e,hβ,ha,he,width,p,U,hp,hM,?_,?_⟩
  · intro x t y
    obtain ⟨hm,h⟩ := hPhysical x t ((e x).symm y)
    exact ⟨hm.comp (e x).symm.measurable,h⟩
  intro f hf
  have hI := (pantsOrbitLabelIso T o).orientationStabilizerIndex_eq
  rw [pantsCutGraph_orientation_index _ _ _ _ (by omega)] at hI
  have hint := hInt f hf
  rw [←hI,Nat.cast_one,inv_one,one_mul] at hint
  refine hint.trans (lintegral_congr fun x => ?_)
  refine (physical_twist_box_eq_original x _).trans ?_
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
