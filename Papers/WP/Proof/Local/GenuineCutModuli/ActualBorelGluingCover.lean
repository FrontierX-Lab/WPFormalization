import Papers.WP.Proof.Local.GenuineCutModuli.ActualBorelWindowTransport
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedCutWeight

/-! Original ordered integration with Borel holonomy on the entire marked chart. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CosetUnfolding WP.V5.Local.CutNielsen WP.V5.Local.CutTree
open WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.Stage1.TrueCutRecording WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

universe u v w

set_option maxHeartbeats 2400000 in
-- Simultaneous disintegration on the actual dependent child measures.
/-- The same marked parent realizes all the actual labelled pieces,
and integrates arbitrary Borel functions on the ordered cut cover. -/
theorem exists_borel_glued_ordered_cover
    {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
    {H : HyperbolicCurveGeometry.{u, v, w} G} (Ambient : AmbientRealization H)
    (hc : CompleteAmbient Ambient) {SB : SourceBundle Ambient hc}
    (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
    {g n r : ℕ} (D : MulticurveCutData n r) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (hg : Stable g n) (i₀ : Fin r)
    (β : ∀ parent : G.Moduli g n (fun _ => 0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (Ambient.model g n parent).surface).group)
    (hLabels : SourceLabelsAgree Ambient hc β W₀ hg)
    (hBase : ∃ σ : G.Moduli g n (fun _ => 0) →
        FN.MarkedRepresentation (W₀.typeData g n hg).referencePeripheral,
      Measurable σ ∧ ∀ q, (W₀.typeData g n hg).moduli (FN.toUnmarkedClass (σ q)) = q ∧
        ∃ d : Deck (W₀.typeData g n hg).reference.val ≃* Deck (SB.group g n hg q),
          (∀ u, (d u : PSL2) = (σ q).val.hom u) ∧
          ∀ j, d ((W₀.typeData g n hg).referencePeripheral.generator j) =
            ((W₀.typeData g n hg).sourceCusps q).peripheral.generator j)
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components) :
    let S := W₀.typeData g n hg
    let P := S.referencePeripheral
    let R := S.reference
    ∃ (E : ReferencePants R P g) (B₀ : FN.ClassicalFNCoordinates E)
      (kept : Fin r ↪ Fin (pantsDimension g n))
      (chart : MarkedClass P ≃ᵐ PositiveLengths r × ((Fin r → ℝ) × CutFNPositiveChildren D)),
      let a := fun i => E.axis (kept i)
      let coord := B₀.chart
      let b := fun i => (a i).deck
      let place := fun (x : PositiveLengths r) (t : Fin r → ℝ) (y : PieceTuple (G := G) D x.val) =>
        chart.symm (x,t,jointTwistCoordinates W₀ Slices D st x y)
      IsSimpleCut R.val a ∧
      ∃ (width : MarkedClass P → ℝ)
        (p : ∀ z, ActualPoint Ambient hc β D (width z))
        (U : ∀ z, OriginalMarkedWindowTransport Ambient hc W₀ hg β D (width z) (p z) a),
      (∀ z, FN.toMarkedClass (U z).marked = z ∧ (p z).1 = S.q z) ∧
      (∀ i, Measurable (fun z => ((U z).axes i).deck.val)) ∧
      (∀ x t y, Measurable (fun z => place x t z) ∧
        (∀ i, (coord (place x t y)).val.1 (kept i) = x.val i) ∧
        (∀ i, (coord (place x t y)).val.2 (kept i) = t i) ∧
        ActualMarkedWindowPieceAgreement Ambient hc W₀ Slices β D st
          (width (place x t y)) (p (place x t y)) ⟨x,y⟩) ∧
      ∀ f : ReferenceOrderedCutCover S b → ℝ≥0∞, Measurable f →
        (∫⁻ z, f z ∂referenceOrderedCutWP S b) =
          (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
            ∫⁻ x : PositiveLengths r, (∫⁻ t in physicalTwistBox x,
              ∫⁻ y : PieceTuple (G := G) D x.val,
                f (markedToReferenceOrderedCutCover S b (place x t y)) ∂pieceWP (G := G) D x.val)
                  ∂positiveLengthMeasure := by
  classical
  let S := W₀.typeData g n hg
  let P := S.referencePeripheral
  let R := S.reference
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  obtain ⟨E,B₀,kept,chart,ha,⟨I⟩,hChart,hLen,hTw,_,hWindow,hFibre⟩ :=
    exists_decorated_physical_cut_chart Ambient hc W₀ Slices D st hg i₀ β hLabels hConn hEuler
  let a := fun i => E.axis (kept i)
  let b := fun i => (a i).deck
  let T := referenceOrderedOrientedStabilizer S.markingGroup a
  let π := markedToReferenceOrderedCutCover S b
  let _ : MulAction (MappingClass P S.markingGroup) (MarkedClass P) := S.markingAction.action
  obtain ⟨σ,hσ,hσq⟩ := hBase
  obtain ⟨width,p,U,hp,hM⟩ :=
    exists_actual_borel_window Ambient hc W₀ hg l a ha β D I hLabels σ hσ hσq
  refine ⟨E,B₀,kept,chart,ha,width,p,U,hp,hM,?_,?_⟩
  · intro x t y
    refine ⟨chart.symm.measurable.comp (measurable_const.prodMk
      (measurable_const.prodMk (jointTwistCoordinates_spec W₀ Slices D st x).1)),?_,?_,?_⟩
    · intro i
      rw [← hLen,chart.apply_symm_apply]
    · intro i
      rw [← hTw,chart.apply_symm_apply]
    · let z := chart.symm (x,t,jointTwistCoordinates W₀ Slices D st x y)
      have he := hWindow (width z) (p z) (U z)
      change ActualMarkedWindowPieceAgreement Ambient hc W₀ Slices β D st (width z) (p z)
        (markedParametersToCutModuli W₀ Slices D st (markedCutOfJointCoordinates W₀ Slices D st
          (chart (FN.toMarkedClass (U z).marked)).1 (chart (FN.toMarkedClass (U z).marked)).2.2))
          at he
      have hz : chart (FN.toMarkedClass (U z).marked) =
          (x,t,jointTwistCoordinates W₀ Slices D st x y) := by
        rw [(hp z).1]
        exact chart.apply_symm_apply _
      rw [hz] at he
      rw [← (jointTwistCoordinates_spec W₀ Slices D st x).2 y]
      exact he
  intro f hf
  obtain ⟨w,hw,hOrbit,hWeight⟩ := exists_original_oriented_cut_weight W₀ S l a ha D I
  have hπ := measurable_markedToReferenceOrderedCutCover S b
  have hm : Measurable (f ∘ π) := hf.comp hπ
  have hi (k : T) (p : MarkedClass P) :
      (f ∘ π) (WPSource.move P S.markingAction k.val.val p) = (f ∘ π) p :=
    congrArg f (((markedToReferenceOrderedCutCover_fibres S b p
      (WPSource.move P S.markingAction k.val.val p)).mpr ⟨k.val,rfl⟩).symm)
  rw [hWeight f hf]
  congr 1
  let Z := (Fin r → ℝ) × CutFNPositiveChildren D
  let ν := Measure.pi fun c => positiveCoordinateMeasure (D.genus c) (D.boundaryCount c)
  let q (p : PositiveLengths r × Z) := f (π (chart.symm p)) * w (chart.symm p)
  have hq : Measurable q := (hm.comp chart.symm.measurable).mul (hw.comp chart.symm.measurable)
  let _ (c : Fin D.components) : SigmaFinite (positiveCoordinateMeasure (D.genus c)
    (D.boundaryCount c)) :=
    SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable
      (by rw [positiveCoordinateMeasure_map]; infer_instance)
  let _ : SigmaFinite (positiveLengthMeasure : Measure (PositiveLengths r)) := by
    refine SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable ?_
    let Pos : Set (Fin r → ℝ) := {a | ∀ i, 0 < a i}
    have hPos : MeasurableSet Pos := by
      rw [show Pos = ⋂ i : Fin r, {a : Fin r → ℝ | 0 < a i} by ext a; simp [Pos]]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
    change SigmaFinite (((volume : Measure (Fin r → ℝ)).comap (Subtype.val : Pos →
      _)).map Subtype.val)
    rw [map_comap_subtype_coe hPos]
    infer_instance
  have he (m : MarkedClass P) : f (π m) * w m = q (chart m) := by
    simp only [q,chart.symm_apply_apply]
  change (∫⁻ m, f (π m) * w m ∂markedFNMeasure S.fn) = _
  simp_rw [he]
  rw [hChart.lintegral_comp hq,lintegral_prod _ hq.aemeasurable]
  exact lintegral_congr (hFibre (f ∘ π) hm hi w hw hOrbit)

end WP.V5.GenuineChildCut
