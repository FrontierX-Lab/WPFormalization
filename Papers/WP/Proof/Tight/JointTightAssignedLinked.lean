import Papers.WP.Proof.Tight.JointTightExactUnfold

/-! Preserve the actual identifications of each chamber in the exact
integral formula, so the converse gluing criterion reads the same maps. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightAssignedLinked
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open TightFibre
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
theorem split_chart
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
    let K := fun t => W₀.typeData (D.genus t) (D.boundaryCount t) (st t)
    let Y := PositiveLengths r × ((Fin r → ℝ) × CutFNPositiveChildren D)
    ∃ (E : ReferencePants R P g) (C : MeasurablePhysicalFNCoordinates E L.val)
      (kept : Fin r ↪ Fin (pantsDimension g n))
      (chart : BorderedWP.MarkedClass P L.val ≃ᵐ Y)
      (J : ∀ t : Fin D.components, Deck (K t).reference.val →* Deck R.val),
      let a := fun i => E.axis (kept i)
      let T := referenceOrderedOrientedStabilizer Aut a
      let X := BorderedWP.MarkedRepresentation P L.val
      let pt := fun ρ : X => BorderedWP.toMarkedClass ρ
      (let G₀ := actualReferencePantsCut R l P E
       CuspChamber.Identified W₀ R l P G₀.classes G₀.injective G₀.simple G₀.disjoint
         (actual_reference_native_finite_area R l) kept D st J) ∧
      (∀ t, CuspTag.Side P (E.axis ∘ kept) D t (K t).referencePeripheral (J t)) ∧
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
      (∀ (ρ : X) (t : Fin D.components),
        let A := inheritedCutLengths D t L.val (chart (pt ρ)).1.val
        ∃ (hA : ∀ j, 0 ≤ A j) (σ : BorderedWP.MarkedRepresentation (K t).referencePeripheral A),
          σ.val = restrictMarkedHolonomy (J t) ρ.val ∧
          ((Slices.typeSource _ _ (st t)).family.coordinates A hA).chart
            (BorderedWP.toMarkedClass σ) = (chart (pt ρ)).2.2 t) ∧
      ∀ (w : BorderedWP.MarkedClass P L.val → ℝ≥0∞), Measurable w →
        (∀ p, (∑' k : T, w (BorderedWP.move P _ B k.val.val p)) = 1) →
        ∀ x : PositiveLengths r,
        let lengths := fun c => inheritedCutLengths D c L.val x.val
        ∀ hNN : ∀ c i, 0 ≤ lengths c i,
        ∀ test : (∀ c, G.Moduli (D.genus c) (D.boundaryCount c) (lengths c)) → ℝ≥0∞,
        Measurable test →
        (∫⁻ z : (Fin r → ℝ) × CutFNPositiveChildren D,
          test (fun c => (Slices.typeSource _ _ (st c)).originalChildQuotient
            (lengths c) (hNN c)
            (((Slices.typeSource _ _ (st c)).family.coordinates _ (hNN c)).chart.symm
              (z.2 c))) * w (chart.symm (x,z))
          ∂volume.prod (Measure.pi fun c => positiveCoordinateMeasure
            (D.genus c) (D.boundaryCount c))) =
          (∫⁻ y, test y ∂Measure.pi fun c => G.wpMeasure (D.genus c) (D.boundaryCount c)
            (lengths c)) * ∏ i, ENNReal.ofReal (x.val i) := by
  classical
  let S := W₀.typeData g n hg
  let R := S.reference
  let P := S.referencePeripheral
  let Aut := S.markingGroup
  let B := (Slices.typeSource g n hg).family.action L.val L.nonnegative
  let _ : Countable (MappingClass P Aut) := S.sourceMarkingGroup_countable
  obtain ⟨E,C,j,F,J,φ,hCh,hφ,hPeriod,hKernel,hCut,hMeasure,hLength,
    hTwist,hKeep,hRep,hMove⟩ :=
    CuspChamber.chart W₀ Slices D st hg i₀ hConn hEuler l L
  let G₀ := actualReferencePantsCut R l P E
  have hSide (t : Fin D.components) :
      CuspTag.Side P (E.axis ∘ j) D t (W₀.typeData _ _ (st t)).referencePeripheral (J t) := by
    have h := CuspTag.side W₀ R l P G₀.classes G₀.injective G₀.simple G₀.disjoint
      (actual_reference_native_finite_area R l) j D st J hCh t
    exact CuspTag.transport _ _ _ _ _ _ _ (fun i =>
      original_adapted_physical_word_eq_native R P l E (j i)) h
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
  refine ⟨E,C,j,F,J,hCh,hSide,hCut,hMeasure,hLength,hRep,?_⟩
  intro w hw hwNorm x lengths hNN test hTest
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
  refine adapted_integral W₀ Slices D st E C Aut B j F x b
    φ hφ hLength hTwist hKeep hPeriod hKernel ?_ w hw hwNorm test hTest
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

set_option maxHeartbeats 3500000 in
-- The parent and child charts, twist periods and relative kernels share dependent indices.
set_option maxRecDepth 6500 in
-- The inherited marking is represented by the complete adapted pants refinement.
theorem disintegration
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
    let ν := (Slices.typeSource g n hg).family.measure L.val L.nonnegative
    let B := (Slices.typeSource g n hg).family.action L.val L.nonnegative
    let K := fun t => W₀.typeData (D.genus t) (D.boundaryCount t) (st t)
    let Y := PositiveLengths r × ((Fin r → ℝ) × CutFNPositiveChildren D)
    ∃ (E : ReferencePants R P g) (C : MeasurablePhysicalFNCoordinates E L.val)
      (kept : Fin r ↪ Fin (pantsDimension g n))
      (chart : BorderedWP.MarkedClass P L.val ≃ᵐ Y)
      (J : ∀ t : Fin D.components, Deck (K t).reference.val →* Deck R.val),
      let X := BorderedWP.MarkedRepresentation P L.val
      let pt := fun ρ : X => BorderedWP.toMarkedClass ρ
      (let G₀ := actualReferencePantsCut R l P E
       CuspChamber.Identified W₀ R l P G₀.classes G₀.injective G₀.simple G₀.disjoint
         (actual_reference_native_finite_area R l) kept D st J) ∧
      (∀ t, CuspTag.Side P (E.axis ∘ kept) D t (K t).referencePeripheral (J t)) ∧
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
      (∀ (ρ : X) (t : Fin D.components),
        let A := inheritedCutLengths D t L.val (chart (pt ρ)).1.val
        ∃ (hA : ∀ j, 0 ≤ A j) (σ : BorderedWP.MarkedRepresentation (K t).referencePeripheral A),
          σ.val = restrictMarkedHolonomy (J t) ρ.val ∧
          ((Slices.typeSource _ _ (st t)).family.coordinates A hA).chart
            (BorderedWP.toMarkedClass σ) = (chart (pt ρ)).2.2 t) ∧
      let H₀ := referenceOrderedTupleStabilizer Aut (fun i : Fin r => (E.axis (kept i)).deck)
      let T₀ := BorderedWP.MarkedClass P L.val
      let U := BorderedWP.Moduli P L.val
      let lengths := fun x : PositiveLengths r => fun c => inheritedCutLengths D c L.val x.val
      let fibre := fun x => ∀ c, G.Moduli (D.genus c) (D.boundaryCount c) (lengths x c)
      let δ := fun x => Measure.pi fun c =>
        G.wpMeasure (D.genus c) (D.boundaryCount c) (lengths x c)
      let μ : Measure ((Fin r → ℝ) × CutFNPositiveChildren D) :=
        volume.prod (Measure.pi fun c => positiveCoordinateMeasure (D.genus c) (D.boundaryCount c))
      ∀ (t : T₀ → ℝ≥0∞), Measurable t →
      (∀ (k : H₀) (x : T₀), t (BorderedWP.move P _ B k.val x) = t x) →
      ∀ u : U → ℝ≥0∞,
      (∀ᵐ z ∂ν, ∀ x, BorderedWP.forgetMarking P _ x = z →
        (∑' c : MappingClass P Aut ⧸ H₀, t (BorderedWP.move P _ B c.out⁻¹ x)) = u z) →
      ∀ (test : ∀ x, fibre x → ℝ≥0∞), (∀ x, Measurable (test x)) →
      ∀ hNN : ∀ x c i, 0 ≤ lengths x c i,
      (∀ᵐ x ∂positiveLengthMeasure, ∀ᵐ z ∂μ,
        t (chart.symm (x,z)) = test x (fun c =>
          (Slices.typeSource _ _ (st c)).originalChildQuotient (lengths x c) (hNN x c)
          (((Slices.typeSource _ _ (st c)).family.coordinates _ (hNN x c)).chart.symm
            (z.2 c)))) →
      let kernel := fun x : PositiveLengths r =>
        (∫⁻ y, test x y ∂δ x) * ∏ i, ENNReal.ofReal (x.val i)
      (∫⁻ z, u z ∂ν) =
        (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ * ∫⁻ x, kernel x ∂positiveLengthMeasure := by
  classical
  let S := W₀.typeData g n hg
  let R := S.reference
  let P := S.referencePeripheral
  let Aut := S.markingGroup
  let N := Slices.typeSource g n hg
  let B := N.family.action L.val L.nonnegative
  let _ : Countable (MappingClass P Aut) := S.sourceMarkingGroup_countable
  obtain ⟨E,C,j,F,J,hCh,hSide,hCut,hMeasure,hLength,hRep,hFibre⟩ :=
    split_chart W₀ Slices D st hg i₀ hConn hEuler l L
  refine ⟨E,C,j,F,J,hCh,hSide,hCut,hMeasure,hLength,hRep,?_⟩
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
  obtain ⟨w,hw,hW,hOrbit⟩ :=
    TightExactUnfold.orbit_weight B a (N.family.charts L.val L.nonnegative) l
  intro H₀ T₀ U lengths fibre δ μ₀ t ht hi u hu test hTest hNN hMatch kernel
  have hInt := hOrbit t ht hi u hu
  rw [hIndex] at hInt
  let Y := (Fin r → ℝ) × CutFNPositiveChildren D
  let μ : Measure Y := volume.prod (Measure.pi fun c =>
    positiveCoordinateMeasure (D.genus c) (D.boundaryCount c))
  let _ (c : Fin D.components) :
      SigmaFinite (positiveCoordinateMeasure (D.genus c) (D.boundaryCount c)) :=
    SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
      rw [positiveCoordinateMeasure_map]; infer_instance)
  let _ : SigmaFinite μ := by unfold μ; infer_instance
  let v := fun p : PositiveLengths r × Y => t (F.symm p) * w (F.symm p)
  have hv : Measurable v := (ht.comp F.symm.measurable).mul (hw.comp F.symm.measurable)
  have hEq : (fun x => ∫⁻ z, v (x,z) ∂μ) =ᵐ[positiveLengthMeasure] kernel := by
    filter_upwards [hMatch] with x hx
    have h := hFibre w hw hW x (hNN x) (test x) (hTest x)
    refine Eq.trans ?_ h
    apply lintegral_congr_ae
    filter_upwards [hx] with z hz
    exact congrArg (fun a => a * w (F.symm (x,z))) hz
  have he (p : T₀) : t p * w p = v (F p) := by
    unfold v
    rw [F.symm_apply_apply]
  have hn : (D.orientationStabilizerIndex : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt D.orientationStabilizerIndex_pos)
  have hp : (∫⁻ p, t p * w p ∂BorderedWP.markedFNMeasure
        (N.family.coordinates L.val L.nonnegative)) =
      ∫⁻ x, kernel x ∂positiveLengthMeasure := by
    simp_rw [he]
    rw [hMeasure.lintegral_comp hv,lintegral_prod _ hv.aemeasurable]
    exact lintegral_congr_ae hEq
  rw [← hp, hInt, ← mul_assoc, ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _), one_mul]

end WP.V5.GenuineChildCut.TightAssignedLinked
end
