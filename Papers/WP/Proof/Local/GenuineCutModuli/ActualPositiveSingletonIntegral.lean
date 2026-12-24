import Papers.WP.Proof.Local.GenuineCutModuli.ActualPositiveOrbitWeight

/-! One actual unoriented reference orbit at every fixed exterior length vector. -/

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
theorem exists_positive_singleton_orbit_integral
    {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {Ambient : AmbientRealization H}
    {hc : CompleteAmbient Ambient} {SB : SourceBundle Ambient hc}
    (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
    {g n : ℕ} (D : MulticurveCutData n 1) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (hg : Stable g n)
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + 1 + 1 = g + D.components)
    (l : SL2Lift (Deck (W₀.typeData g n hg).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {Z₀ : Set (Fin n)} (L : LengthFace n Z₀) :
    let S := W₀.typeData g n hg
    let R := S.reference
    let P := S.referencePeripheral
    let Aut := S.markingGroup
    let ν := (Slices.typeSource g n hg).family.measure L.val L.nonnegative
    ∃ (E : ReferencePants R P g) (kept : Fin 1 ↪ Fin (pantsDimension g n)),
      (let κ := (actualReferencePantsCut R l P E).classes ∘ kept
       let F := actualReferencePantsCut R l P E
       Nonempty ((cutData l.group κ (F.injective.comp kept.injective)
         (fun i => F.simple (kept i)) (fun i j h => F.disjoint (kept i) (kept j)
           (kept.injective.ne h))
         (actual_reference_native_finite_area R l)
         (peripheralCuspClassEquiv R.val l P)).Isomorphism D)) ∧
      ∀ f : ℝ → ℝ≥0∞, Measurable f →
        let test := referenceOrbitLengthTest (L:=L.val) Aut (E.axis (kept 0)).deck f
        Measurable test ∧
        (D.orientationStabilizerIndex : ℝ≥0∞) * (∫⁻ z, test z ∂ν) =
        ∫⁻ x : PositiveLengths 1, f (x.val 0) *
          ((Measure.pi fun c => G.wpMeasure (D.genus c) (D.boundaryCount c)
            (inheritedCutLengths D c L.val x.val)) univ * ENNReal.ofReal (x.val 0))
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
    exists_positive_measured_fibre_disintegration W₀ Slices D st hg 0 hConn hEuler l L
  refine ⟨E,j,hCut,?_⟩
  let a (i : Fin 1) := E.axis (j i)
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
  have hConst : a = fun _ : Fin 1 => E.axis (j 0) := by
    funext i
    rw [Subsingleton.elim i 0]
  rw [hConst] at hIndex
  obtain ⟨w,hw,hWeight,hOrbit⟩ := exists_positive_physical_orbit_weight C B (j 0)
    (N.family.charts L.val L.nonnegative) l
  have hW : ∀ p, (∑' k : T, w (BorderedWP.move P _ B k.val.val p)) = 1 := by
    unfold T
    rw [hConst]
    exact hWeight
  intro f hMeas
  obtain ⟨hTest,hInt⟩ := hOrbit f hMeas
  refine ⟨hTest,?_⟩
  rw [hIndex] at hInt
  refine hInt.symm.trans ?_
  let Y := (Fin 1 → ℝ) × CutFNPositiveChildren D
  let μ : Measure Y := volume.prod (Measure.pi fun c =>
    positiveCoordinateMeasure (D.genus c) (D.boundaryCount c))
  let _ (c : Fin D.components) :
      SigmaFinite (positiveCoordinateMeasure (D.genus c) (D.boundaryCount c)) :=
    SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
      rw [positiveCoordinateMeasure_map]; infer_instance)
  let _ : SigmaFinite μ := by unfold μ; infer_instance
  let v (p : PositiveLengths 1 × Y) := f (p.1.val 0) * w (F.symm p)
  have hv : Measurable v :=
    (hMeas.comp ((measurable_pi_apply 0).comp
      (measurable_subtype_coe.comp measurable_fst))).mul (hw.comp F.symm.measurable)
  have eqV (p : BorderedWP.MarkedClass P L.val) :
      f ((C.chart p).val.1 (j 0)) * w p = v (F p) := by
    unfold v
    rw [hLength,F.symm_apply_apply]
  simp_rw [eqV]
  rw [hMeasure.lintegral_comp hv,lintegral_prod _ hv.aemeasurable]
  refine lintegral_congr fun x => ?_
  change (∫⁻ z, f (x.val 0) * w (F.symm (x,z)) ∂μ) = _
  have hz : Measurable (fun z : Y => w (F.symm (x,z))) :=
    hw.comp (F.symm.measurable.comp (measurable_const.prodMk measurable_id))
  rw [lintegral_const_mul _ hz]
  have hx := hFibre w hw hW x
  rw [Fin.prod_univ_one] at hx
  exact congrArg (fun v => f (x.val 0) * v) hx

end WP.V5.GenuineChildCut
