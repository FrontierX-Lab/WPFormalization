import Papers.WP.Proof.Local.GenuineCutModuli.ActualPositiveMeasuredChildren
import Papers.WP.Proof.Local.GenuineCutModuli.ActualPositiveMeasuredFibre

/-! The actual quotient mass on each fixed physical fibre. -/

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
theorem exists_positive_measured_fibre_disintegration
    {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {Ambient : AmbientRealization H}
    {hc : CompleteAmbient Ambient} {SB : SourceBundle Ambient hc}
    (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
    {g n r : ℕ} (D : MulticurveCutData n r) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (hg : Stable g n) (i₀ : Fin r)
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components)
    (l : SL2Lift (Deck (W₀.typeData g n hg).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {Z₀ : Set (Fin n)} (L : LengthFace n Z₀) :
    let S := W₀.typeData g n hg
    let R := S.reference
    let P := S.referencePeripheral
    let Aut := S.markingGroup
    let B := (Slices.typeSource g n hg).family.action L.val L.nonnegative
    let Y := PositiveLengths r × ((Fin r → ℝ) × CutFNPositiveChildren D)
    ∃ (E : ReferencePants R P g) (C : MeasurablePhysicalFNCoordinates E L.val)
      (kept : Fin r ↪ Fin (pantsDimension g n))
      (chart : BorderedWP.MarkedClass P L.val ≃ᵐ Y),
      let a := fun i => E.axis (kept i)
      let T := referenceOrderedOrientedStabilizer Aut a
      (let κ := (actualReferencePantsCut R l P E).classes ∘ kept
       let F := actualReferencePantsCut R l P E
       Nonempty ((cutData l.group κ (F.injective.comp kept.injective)
         (fun i => F.simple (kept i)) (fun i j h => F.disjoint (kept i) (kept j)
           (kept.injective.ne h))
         (actual_reference_native_finite_area R l)
         (peripheralCuspClassEquiv R.val l P)).Isomorphism D)) ∧
      MeasurePreserving chart (BorderedWP.markedFNMeasure
        ((Slices.typeSource g n hg).family.coordinates L.val L.nonnegative))
        (positiveLengthMeasure.prod (volume.prod
          (Measure.pi fun c => positiveCoordinateMeasure (D.genus c) (D.boundaryCount c)))) ∧
      (∀ p i, (chart p).1.val i = (C.chart p).val.1 (kept i)) ∧
      ∀ (w : BorderedWP.MarkedClass P L.val → ℝ≥0∞), Measurable w →
        (∀ p, (∑' k : T, w (BorderedWP.move P _ B k.val.val p)) = 1) →
        ∀ x : PositiveLengths r,
        (∫⁻ z : (Fin r → ℝ) × CutFNPositiveChildren D, w (chart.symm (x,z))
          ∂volume.prod (Measure.pi fun c => positiveCoordinateMeasure
            (D.genus c) (D.boundaryCount c))) =
          (Measure.pi fun c => G.wpMeasure (D.genus c) (D.boundaryCount c)
            (inheritedCutLengths D c L.val x.val)) univ * ∏ i, ENNReal.ofReal (x.val i) := by
  classical
  let S := W₀.typeData g n hg
  let R := S.reference
  let P := S.referencePeripheral
  let Aut := S.markingGroup
  let B := (Slices.typeSource g n hg).family.action L.val L.nonnegative
  let _ : Countable (MappingClass P Aut) := S.sourceMarkingGroup_countable
  obtain ⟨E,C,j,F,J,φ,hφ,hPeriod,hKernel,hCut,hMeasure,hLength,hTwist,hKeep,hRep,hMove⟩ :=
    exists_positive_measured_children_with_restriction W₀ Slices D st hg i₀ hConn hEuler l L
  let a (i : Fin r) := E.axis (j i)
  let T := referenceOrderedOrientedStabilizer Aut a
  have hBase (k : T) (p : BorderedWP.MarkedClass P L.val) :
      (F (BorderedWP.move P _ B k.val.val p)).1 = (F p).1 := by
    apply Subtype.ext
    funext i
    rw [hLength,hLength]
    obtain ⟨f,hf,hW⟩ := exists_original_oriented_cut_based_representative P Aut a k⁻¹
    have hf' : mappingClassOf P Aut f⁻¹ = k.val.val := by
      rw [map_inv,hf]
      change (k.val.val⁻¹)⁻¹ = k.val.val
      exact inv_inv _
    obtain ⟨d,hd⟩ := hW i
    rw [←hf']
    exact positive_oriented_preserves_cuff_length E C Aut B (j i) f d hd p
  refine ⟨E,C,j,F,hCut,hMeasure,hLength,?_⟩
  intro w hw hwNorm x
  let Z (c : Fin D.components) := {u | inheritedCutLengths D c L.val x.val u = 0}
  have hN (c : Fin D.components) (u : Fin (D.boundaryCount c)) :
      0 ≤ inheritedCutLengths D c L.val x.val u := by
    unfold inheritedCutLengths
    cases (Fintype.equivFin (D.Boundary c)).symm u with
    | inl z => exact L.nonnegative z.val
    | inr z => exact (x.property z.val.1).le
  let b (c : Fin D.components) : LengthFace (D.boundaryCount c) (Z c) :=
    ⟨inheritedCutLengths D c L.val x.val,fun u =>
      ⟨fun h => h,fun h => lt_of_le_of_ne (hN c u) (Ne.symm h)⟩⟩
  refine lintegral_positive_adapted_measured_fibre W₀ Slices D st E C Aut B j F x b
    φ hφ hLength hTwist hKeep hPeriod hKernel ?_ w hw hwNorm
  intro k t y c
  let H := (Slices.typeSource _ _ (st c)).family
  let χ := (H.coordinates (b c).val (b c).nonnegative).chart
  let z : CutFNPositiveChildren D := fun d =>
    ((Slices.typeSource _ _ (st d)).family.coordinates _ (b d).nonnegative).chart (y d)
  let p := F.symm (x,(t,z))
  let q := BorderedWP.move P _ B k.val.val p
  have hp : F p = (x,(t,z)) := F.apply_symm_apply _
  have hq : (F q).1 = x := (hBase k p).trans (congrArg Prod.fst hp)
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep p
  have hpρ : BorderedWP.toMarkedClass ρ = p := hρ
  let _ := Aut.inner_normal
  obtain ⟨f,hf⟩ := QuotientGroup.mk_surjective k.val.val
  have hf' : mappingClassOf P Aut f = k.val.val := hf
  let τ : BorderedWP.MarkedRepresentation P L.val :=
    ⟨BorderedWP.precompose P _ f ρ,B.admissible f ρ⟩
  have hqτ : BorderedWP.toMarkedClass τ = q := by
    change _ = BorderedWP.move P _ B k.val.val p
    rw [←hf',←hpρ,BorderedWP.move,B.on_representatives]
  have get (r₀ : BorderedWP.MarkedRepresentation P L.val)
      (hr : (F (BorderedWP.toMarkedClass r₀)).1 = x) :
      ∃ u : BorderedWP.MarkedRepresentation (pieceReference W₀ D st c) (b c).val,
        u.val = restrictMarkedHolonomy (J c) r₀.val ∧
        χ (BorderedWP.toMarkedClass u) = (F (BorderedWP.toMarkedClass r₀)).2.2 c := by
    have rep := hRep r₀ c
    dsimp only at rep
    rw [hr] at rep
    obtain ⟨_,u,hu,hm⟩ := rep
    exact ⟨u,hu,hm⟩
  obtain ⟨u,hu,hU⟩ := get ρ (by rw [hpρ,hp])
  obtain ⟨v,hv,hV⟩ := get τ (by rw [hqτ,hq])
  rw [hpρ,hp] at hU
  rw [hqτ] at hV
  have hy : BorderedWP.toMarkedClass u = y c := χ.injective hU
  have ha := hMove k f hf' c (b c).val (b c).nonnegative ρ u v hu hv
  rw [hy] at ha
  change χ.symm ((F q).2.2 c) = _
  rw [←hV,χ.symm_apply_apply]
  exact ha

end WP.V5.GenuineChildCut
