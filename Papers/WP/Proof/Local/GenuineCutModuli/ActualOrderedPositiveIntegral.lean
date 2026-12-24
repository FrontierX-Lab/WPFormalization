import Papers.WP.Proof.Local.GenuineCutModuli.ActualOrderedPositiveWeight

/-! Ordered relative multicurves at fixed exterior lengths on every face. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

universe u v w

set_option maxHeartbeats 3500000 in
-- The parent and child charts, twist periods and relative kernels share dependent indices.
set_option maxRecDepth 6500 in
-- The inherited marking is represented by the complete adapted pants refinement.
theorem exists_positive_ordered_orbit_integral
    {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {Ambient : AmbientRealization H}
    {hc : CompleteAmbient Ambient} {SB : SourceBundle Ambient hc}
    (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
    {g n r : ℕ} (D : MulticurveCutData n r) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (hg : Stable g n) (e₀ : Fin r)
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components)
    (l : SL2Lift (Deck (W₀.typeData g n hg).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {Z₀ : Set (Fin n)} (L : LengthFace n Z₀) :
    let S := W₀.typeData g n hg
    let R := S.reference
    let P := S.referencePeripheral
    let Aut := S.markingGroup
    let ν := (Slices.typeSource g n hg).family.measure L.val L.nonnegative
    let B := (Slices.typeSource g n hg).family.action L.val L.nonnegative
    ∃ (E : ReferencePants R P g) (C : MeasurablePhysicalFNCoordinates E L.val)
      (kept : Fin r ↪ Fin (pantsDimension g n))
      (σ : BorderedWP.Moduli P L.val → BorderedWP.MarkedClass P L.val),
      Measurable σ ∧ Function.RightInverse σ (BorderedWP.forgetMarking P L.val) ∧
      (let κ := (actualReferencePantsCut R l P E).classes ∘ kept
       let F := actualReferencePantsCut R l P E
       Nonempty ((cutData l.group κ (F.injective.comp kept.injective)
         (fun i => F.simple (kept i)) (fun i j h => F.disjoint (kept i) (kept j)
           (kept.injective.ne h))
         (actual_reference_native_finite_area R l)
         (peripheralCuspClassEquiv R.val l P)).Isomorphism D)) ∧
      ∀ f : (Fin r → ℝ) → ℝ≥0∞, Measurable f →
        let H := referenceOrderedTupleStabilizer Aut (fun i => (E.axis (kept i)).deck)
        let test (z : BorderedWP.Moduli P L.val) :=
          ∑' c : MappingClass P Aut ⧸ H,
            f (fun i => (C.chart (BorderedWP.move P _ B c.out⁻¹ (σ z))).val.1 (kept i))
        Measurable test ∧
        (D.orientationStabilizerIndex : ℝ≥0∞) * (∫⁻ z, test z ∂ν) =
        ∫⁻ x : PositiveLengths r, f x.val *
          ((Measure.pi fun c => G.wpMeasure (D.genus c) (D.boundaryCount c)
            (inheritedCutLengths D c L.val x.val)) univ * ∏ e, ENNReal.ofReal (x.val e))
            ∂positiveLengthMeasure := by
  classical
  let S := W₀.typeData g n hg
  let R := S.reference
  let P := S.referencePeripheral
  let Aut := S.markingGroup
  let N := Slices.typeSource g n hg
  let B := N.family.action L.val L.nonnegative
  let _ : Countable (MappingClass P Aut) := S.sourceMarkingGroup_countable
  obtain ⟨E,C,j,F,hCut,hMeasure,hLength,hFibre⟩ :=
    exists_positive_measured_fibre_disintegration W₀ Slices D st hg e₀ hConn hEuler l L
  let a (i : Fin r) := E.axis (j i)
  let T := referenceOrderedOrientedStabilizer Aut a
  have ha : IsSimpleCut R.val a :=
    ⟨fun i => E.simple (j i),fun i k h => E.disjoint (j i) (j k) (j.injective.ne h)⟩
  let κ := prescribedNativeTuple R.val l a
  let hκ := prescribedNativeTuple_simple_disjoint R.val l a ha
  let hf := actual_reference_native_finite_area R l
  let P₀ := peripheralCuspClassEquiv R.val l P
  let G₀ := actualReferencePantsCut R l P E
  have hSame := original_native_cut_descriptor_tuple_congr l.group κ (G₀.classes ∘ j)
    hκ.1 (G₀.injective.comp j.injective) hκ.2.1 (fun i => G₀.simple (j i)) hκ.2.2
    (fun i k h => G₀.disjoint (j i) (j k) (j.injective.ne h)) hf P₀
      (original_adapted_prescribed_native_tuple R l P E j)
  have hIso : Nonempty ((cutData l.group κ hκ.1 hκ.2.1 hκ.2.2 hf P₀).Isomorphism D) := by
    rw [hSame]
    exact hCut
  obtain ⟨I⟩ := hIso
  have hIndex := (original_reference_cut_orientation_index W₀ S l a ha).trans
    I.orientationStabilizerIndex_eq
  obtain ⟨σ,w,hσ,hRight,hw,hW,hOrbit⟩ := exists_positive_ordered_orbit_weight C B j
    (N.family.charts L.val L.nonnegative) l
  refine ⟨E,C,j,σ,hσ,hRight,hCut,?_⟩
  intro f hMeas
  obtain ⟨hTest,hInt⟩ := hOrbit f hMeas
  refine ⟨hTest,?_⟩
  rw [hIndex] at hInt
  refine hInt.symm.trans ?_
  let Y := (Fin r → ℝ) × CutFNPositiveChildren D
  let μ : Measure Y := volume.prod (Measure.pi fun c =>
    positiveCoordinateMeasure (D.genus c) (D.boundaryCount c))
  let _ (c : Fin D.components) :
      SigmaFinite (positiveCoordinateMeasure (D.genus c) (D.boundaryCount c)) :=
    SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
      rw [positiveCoordinateMeasure_map]; infer_instance)
  let _ : SigmaFinite μ := by unfold μ; infer_instance
  let v (p : PositiveLengths r × Y) := f p.1.val * w (F.symm p)
  have hv : Measurable v :=
    (hMeas.comp (measurable_subtype_coe.comp measurable_fst)).mul (hw.comp F.symm.measurable)
  have eqV (p : BorderedWP.MarkedClass P L.val) :
      f (fun i => (C.chart p).val.1 (j i)) * w p = v (F p) := by
    unfold v
    rw [F.symm_apply_apply, show (F p).1.val = _ from funext (hLength p)]
  simp_rw [eqV]
  rw [hMeasure.lintegral_comp hv,lintegral_prod _ hv.aemeasurable]
  refine lintegral_congr fun x => ?_
  change (∫⁻ z, f x.val * w (F.symm (x,z)) ∂μ) = _
  have hz : Measurable (fun z : Y => w (F.symm (x,z))) :=
    hw.comp (F.symm.measurable.comp (measurable_const.prodMk measurable_id))
  rw [lintegral_const_mul _ hz]
  have hx := hFibre w hw hW x
  exact congrArg (fun v => f x.val * v) hx

end WP.V5.GenuineChildCut
