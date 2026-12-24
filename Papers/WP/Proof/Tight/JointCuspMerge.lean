import Papers.WP.Proof.Tight.JointCuspRecover
import Papers.WP.Proof.Tight.JointCuspFit

/-! The physical chart retains both directions of the chamber correspondence. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspMerge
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
      (∀ t, CuspTag.Side P (E.axis ∘ kept) D t (K t).referencePeripheral (J t)) ∧
      CuspCarry.Ready (E.axis ∘ kept) D (fun t => (K t).reference)
        (fun t => (K t).referencePeripheral) J ∧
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
  have hReady : CuspCarry.Ready (E.axis ∘ j) D
      (fun t => (W₀.typeData _ _ (st t)).reference)
      (fun t => (W₀.typeData _ _ (st t)).referencePeripheral) J := by
    have h := CuspRecover.recover W₀ R l P G₀.classes G₀.injective G₀.simple G₀.disjoint
      (actual_reference_native_finite_area R l) j D st J hCh
    exact CuspCarry.transport _ _ _ _ _ _ (fun i =>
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
  refine ⟨E,C,j,F,J,hSide,hReady,hCut,hMeasure,hLength,hRep,?_⟩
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
    let B := (Slices.typeSource g n hg).family.action L.val L.nonnegative
    let K := fun t => W₀.typeData (D.genus t) (D.boundaryCount t) (st t)
    let Y := PositiveLengths 1 × ((Fin 1 → ℝ) × CutFNPositiveChildren D)
    ∃ (E : ReferencePants R P g) (C : MeasurablePhysicalFNCoordinates E L.val)
      (kept : Fin 1 ↪ Fin (pantsDimension g n))
      (chart : BorderedWP.MarkedClass P L.val ≃ᵐ Y)
      (J : ∀ t : Fin D.components, Deck (K t).reference.val →* Deck R.val),
      let X := BorderedWP.MarkedRepresentation P L.val
      let pt := fun ρ : X => BorderedWP.toMarkedClass ρ
      (∀ t, CuspTag.Side P (E.axis ∘ kept) D t (K t).referencePeripheral (J t)) ∧
      CuspCarry.Ready (E.axis ∘ kept) D (fun t => (K t).reference)
        (fun t => (K t).referencePeripheral) J ∧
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
      let H₀ := referenceOrderedTupleStabilizer Aut (fun _ : Fin 1 => (E.axis (kept 0)).deck)
      let T₀ := BorderedWP.MarkedClass P L.val
      let U := BorderedWP.Moduli P L.val
      let lengths := fun x : PositiveLengths 1 => fun c => inheritedCutLengths D c L.val x.val
      let fibre := fun x => ∀ c, G.Moduli (D.genus c) (D.boundaryCount c) (lengths x c)
      let δ := fun x => Measure.pi fun c =>
        G.wpMeasure (D.genus c) (D.boundaryCount c) (lengths x c)
      let μ : Measure ((Fin 1 → ℝ) × CutFNPositiveChildren D) :=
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
      let kernel := fun x : PositiveLengths 1 =>
        (∫⁻ y, test x y ∂δ x) * ENNReal.ofReal (x.val 0)
      AEMeasurable kernel positiveLengthMeasure ∧
      (D.orientationStabilizerIndex : ℝ≥0∞) * (∫⁻ z, u z ∂ν) =
        ∫⁻ x, kernel x ∂positiveLengthMeasure := by
  classical
  let S := W₀.typeData g n hg
  let R := S.reference
  let P := S.referencePeripheral
  let Aut := S.markingGroup
  let N := Slices.typeSource g n hg
  let B := N.family.action L.val L.nonnegative
  let _ : Countable (MappingClass P Aut) := S.sourceMarkingGroup_countable
  obtain ⟨E,C,j,F,J,hSide,hReady,hCut,hMeasure,hLength,hRep,hFibre⟩ :=
    split_chart W₀ Slices D st hg 0 hConn hEuler l L
  refine ⟨E,C,j,F,J,hSide,hReady,hCut,hMeasure,hLength,hRep,?_⟩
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
  obtain ⟨w,hw,hWeight,hOrbit⟩ := CuspUnfold.orbit_weight (E:=E) B (j 0)
    (N.family.charts L.val L.nonnegative) l
  have hW : ∀ p, (∑' k : T, w (BorderedWP.move P _ B k.val.val p)) = 1 := by
    unfold T
    rw [hConst]
    exact hWeight
  intro H₀ T₀ U lengths fibre δ μ₀ t ht hi u hu test hTest hNN hMatch kernel
  have hInt := hOrbit t ht hi u hu
  rw [hIndex] at hInt
  let Y := (Fin 1 → ℝ) × CutFNPositiveChildren D
  let μ : Measure Y := volume.prod (Measure.pi fun c =>
    positiveCoordinateMeasure (D.genus c) (D.boundaryCount c))
  let _ (c : Fin D.components) :
      SigmaFinite (positiveCoordinateMeasure (D.genus c) (D.boundaryCount c)) :=
    SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
      rw [positiveCoordinateMeasure_map]; infer_instance)
  let _ : SigmaFinite μ := by unfold μ; infer_instance
  let v := fun p : PositiveLengths 1 × Y => t (F.symm p) * w (F.symm p)
  have hv : Measurable v := (ht.comp F.symm.measurable).mul (hw.comp F.symm.measurable)
  have hEq : (fun x => ∫⁻ z, v (x,z) ∂μ) =ᵐ[positiveLengthMeasure] kernel := by
    filter_upwards [hMatch] with x hx
    have h := hFibre w hw hW x (hNN x) (test x) (hTest x)
    rw [Fin.prod_univ_one] at h
    refine Eq.trans ?_ h
    apply lintegral_congr_ae
    filter_upwards [hx] with z hz
    exact congrArg (fun a => a * w (F.symm (x,z))) hz
  refine ⟨(hv.lintegral_prod_right' (ν := μ)).aemeasurable.congr hEq,?_⟩
  have he (p : T₀) : t p * w p = v (F p) := by
    unfold v
    rw [F.symm_apply_apply]
  rw [← hInt]
  simp_rw [he]
  rw [hMeasure.lintegral_comp hv,lintegral_prod _ hv.aemeasurable]
  exact lintegral_congr_ae hEq

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

variable {g p k : ℕ} (hs : Stable g p) (i : Fin p) (J : Finset (Fin k))
  (L : Fin p → ℝ) (hL : ∀ j, 0 ≤ L j) (Slices : ClassicalBorderedSlices W₀)

local notation "D" => cut g i J
local notation "nn" => p + (k + 1)
local notation "hg₀" => CuspCells.more_stable k hs
local notation "hA₀" => append_nonneg L hL (k + 1)
local notation "A₀" => Fin.append L (fun _ : Fin (k + 1) => (0 : ℝ))
local notation "S₀" => (W₀).typeData g nn hg₀
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "N₀" => Slices.typeSource g nn hg₀
local notation "X₀" => BorderedWP.MarkedClass (P₀) (A₀)
local notation "Y₀" => PositiveLengths 1 × ((Fin 1 → ℝ) × CutFNPositiveChildren (D))


set_option maxHeartbeats 3500000 in
-- Keep the measured slicing and the parent selection in one dependent chart.
set_option maxRecDepth 6400 in
-- Both child chambers depend on the chosen length face.
theorem reduction (he : (N₀).toOriginal (A₀) hA₀ =
      (actualWPStableModuliEquiv g nn (A₀) hg₀ hA₀).symm) :
    let K := fun c => (W₀).typeData _ _ (stable g i J hs c)
    ∃ (E : ReferencePants (R₀) (P₀) g) (C : MeasurablePhysicalFNCoordinates E (A₀))
      (j : Fin 1 ↪ Fin (pantsDimension g nn)) (F : X₀ ≃ᵐ (Y₀))
      (ι : ∀ c : Fin 2, Deck (K c).reference.val →* Deck (R₀).val),
      (∀ t, CuspTag.Side (P₀) (E.axis ∘ j) (D) t (K t).referencePeripheral (ι t)) ∧
      CuspCarry.Ready (E.axis ∘ j) (D) (fun t => (K t).reference)
        (fun t => (K t).referencePeripheral) ι ∧
      CuspBounds.Labelled i J E j ∧
      MeasurePreserving F (BorderedWP.markedFNMeasure ((N₀).family.coordinates (A₀) hA₀))
        (positiveLengthMeasure.prod (MeasureTheory.volume.prod
          (Measure.pi fun c => positiveCoordinateMeasure ((D).genus c) ((D).boundaryCount c)))) ∧
      (∀ q r, (F q).1.val r = (C.chart q).val.1 (j r)) ∧
      (∀ (ρ : BorderedWP.MarkedRepresentation (P₀) (A₀)) (c : Fin 2),
        let y := F (BorderedWP.toMarkedClass ρ)
        let A := CuspKernel.lengths g i J L y.1 c
        ∃ (hA : ∀ r, 0 ≤ A r) (σ : BorderedWP.MarkedRepresentation (K c).referencePeripheral A),
          σ.val = restrictMarkedHolonomy (ι c) ρ.val ∧
          ((Slices.typeSource _ _ (stable g i J hs c)).family.coordinates A hA).chart
            (BorderedWP.toMarkedClass σ) = y.2.2 c) ∧
      (CuspShortest.Exact hs i J L hL Slices F → CuspGluing.CellIntegral hs L k i J) := by
  let l := classicalLift (Deck (R₀).val) (R₀).val.property.2
  let _ : DiscreteTopology l.group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  let b : LengthFace nn {r | (A₀) r = 0} :=
    ⟨(A₀), fun r => ⟨fun h => h, fun h => lt_of_le_of_ne ((hA₀) r) (Ne.symm h)⟩⟩
  obtain ⟨E, C, j, F, ι, hSide, hReady, hCut, hMeasure, hLength, hRep, hInt⟩ :=
    disintegration W₀ Slices (D) (stable g i J hs) hg₀
      (connected g i J) (CuspShore.euler g i J) l b
  have hJ : CuspBounds.Labelled i J E j := by
    change Nonempty ((CuspAdapted.diagram l (P₀) (E.axis ∘ j)
      (CuspAdapted.simple E j)).Isomorphism (D))
    rw [CuspAdapted.diagram_eq]
    exact hCut
  refine ⟨E, C, j, F, ι, hSide, hReady, hJ, hMeasure, hLength, hRep, ?_⟩
  intro hExact
  have hFits := CuspShortest.fits hs i J L hL Slices he E C j hJ F hLength hMeasure hExact
  have hMatch := CuspValue.matches_of_fits hs i J L hL Slices he E C j hJ F hLength hFits
  have hRead : CuspRead.Reads hs i J L hL Slices E C j F := by
    obtain ⟨U, hU, h⟩ := hMatch
    refine ⟨U, hU, ?_⟩
    have hu := CuspNoTie.almost_everywhere (hg₀) Slices (A₀) (hA₀) l E C j
      (show (D).components = 2 from rfl) hCut
    have hF := MeasurePreserving.symm F hMeasure
    rw [← hF.map_eq] at hu
    let _ (c : Fin (D).components) :
        SigmaFinite (positiveCoordinateMeasure ((D).genus c) ((D).boundaryCount c)) :=
      SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
        rw [positiveCoordinateMeasure_map]
        infer_instance)
    have h' := Measure.ae_ae_of_ae_prod (ae_of_ae_map F.symm.measurable.aemeasurable hu)
    filter_upwards [h, h'] with x hx hx'
    filter_upwards [hx, hx'] with z hz hz'
    exact ⟨hz, fun _ => hz'⟩
  obtain ⟨t, ht, hi, hCount, U, hU, hChild⟩ := CuspRead.aligned hs i J L hL Slices E C j F hRead
  let u := (CuspCells.region hs k L (i, J)).indicator (fun _ => (1 : ℝ≥0∞))
  let e := (N₀).toOriginal (A₀) hA₀
  obtain ⟨hm, hv⟩ := hInt t ht hi (u ∘ e) hCount
    (fun x => CuspKernel.test g i J L x (U x))
    (fun x => CuspKernel.measurable_test g i J L hs (hU x))
    (inherited_nonneg g i J L hL) hChild
  rw [CuspShore.orientation, Nat.cast_one, one_mul] at hv
  have hu : Measurable u := measurable_const.indicator
    (CuspCells.region_measurable hs k L hL (i, J))
  have he := ((N₀).measure_preserving (A₀) hA₀).lintegral_comp hu
  change (∫⁻ z, (u ∘ e) z ∂(N₀).family.measure (A₀) hA₀) =
    ∫⁻ X, u X ∂actualWPModuliMeasure g nn (A₀) at he
  rw [he] at hv
  unfold u at hv
  rw [lintegral_indicator (CuspCells.region_measurable hs k L hL (i, J)),
    setLIntegral_one] at hv
  exact (congrArg ENNReal.toReal hv).trans (CuspKernel.integral g i J L hs hL hU hm)


open CuspFit
open CuspChoice

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest CuspChoice
open CuspPartition PantsLeaf

local notation "K₀" c:max => (W₀).typeData _ _ (stable g i J hs c)
local notation "Q₀" c:max => (K₀ c).referencePeripheral
local notation "B₀" x:max c:max => CuspKernel.lengths g i J L x c
local notation "μ₀" => markedFNMeasure ((N₀).family.coordinates (A₀) hA₀)
local notation "hS₀" => ∀ g n (st : Stable g n) A hA, (Slices.typeSource g n st).toOriginal A hA =
  (actualWPStableModuliEquiv g n A st hA).symm

include hL

set_option maxHeartbeats 4000000 in
-- Simultaneously read a marked representative and both child points on the same fibre.
set_option maxRecDepth 6500 in
-- The dependent slots are indexed by the original two-component cut.
theorem cell (hS : hS₀) :
    ∃ (E : ReferencePants (R₀) (P₀) g)
      (j : Fin 1 ↪ Fin (pantsDimension g nn))
      (ι : ∀ c : Fin 2, Deck (K₀ c).reference.val →* Deck (R₀).val),
      CuspBounds.Labelled i J E j ∧
      (∀ c, CuspTag.Side (P₀) (E.axis ∘ j) (D) c (Q₀ c) (ι c)) ∧
      CuspCarry.Ready (E.axis ∘ j) (D) (fun c => (K₀ c).reference)
        (fun c => Q₀ c) ι ∧
      (Reassemble hs i J L E j ι → CuspGluing.CellIntegral hs L k i J) := by
  obtain ⟨E, C, j, F, ι, ht, hReady, hJ, hM, hF, hRep, hInt⟩ :=
    CuspMerge.reduction hs i J L hL Slices (hS _ _ _ _ _)
  refine ⟨E, j, ι, hJ, ht, hReady, fun hR => hInt ?_⟩
  refine ⟨CuspMask.pieces g i J L, CuspMask.fits g i J L hs hL, ?_⟩
  have hU := separated hs L hL Slices E C j
  have hM' := MeasurePreserving.symm F hM
  rw [← hM'.map_eq] at hU
  let _ (c : Fin (D).components) :
      SigmaFinite (positiveCoordinateMeasure ((D).genus c) ((D).boundaryCount c)) :=
    SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable (by
      rw [positiveCoordinateMeasure_map]
      infer_instance)
  have h' := Measure.ae_ae_of_ae_prod (ae_of_ae_map F.symm.measurable.aemeasurable hU)
  filter_upwards [h'] with x hx
  intro hl
  filter_upwards [hx] with z hz
  let q := F.symm (x, z)
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep q
  have hq : toMarkedClass ρ = q := hρ
  have hρ' : F (toMarkedClass ρ) = (x, z) := F.eq_symm_apply.mp hq
  have ht' : x.val 0 = radius C (j 0) q := by
    have h := hF (F.symm (x, z)) 0
    rw [F.apply_symm_apply] at h
    exact h
  have hr : x.val 0 = physicalLength (ρ.val.hom (E.axis (j 0)).deck) := by
    rw [← hq] at ht'
    exact ht'.trans (C.actualLength ρ (j 0))
  have hLift (c : Fin 2) :
      let T := Slices.typeSource _ _ (stable g i J hs c)
      let h := inherited_nonneg g i J L hL x c
      ∃ τ : MarkedRepresentation (Q₀ c) (B₀ x c),
        τ.val = restrictMarkedHolonomy (ι c) ρ.val ∧
        (T.family.coordinates (B₀ x c) h).chart.symm (z.2 c) = toMarkedClass τ := by
    intro T h
    have hh := hRep ρ c
    dsimp only at hh
    rw [hρ'] at hh
    obtain ⟨_, τ, hτ, hχ⟩ := hh
    refine ⟨τ, hτ, ?_⟩
    exact (T.family.coordinates _ h).chart.symm_apply_eq.mpr hχ.symm
  choose τ hτ hχ using hLift
  have hy : (fun c =>
      let T := Slices.typeSource _ _ (stable g i J hs c)
      let h := inherited_nonneg g i J L hL x c
      T.originalChildQuotient _ h ((T.family.coordinates _ h).chart.symm (z.2 c))) =
      fun c => (Slices.typeSource _ _ (stable g i J hs c)).originalChildQuotient (B₀ x c)
        (inherited_nonneg g i J L hL x c) (toMarkedClass (τ c)) := by
    funext c
    exact congrArg ((Slices.typeSource _ _ (stable g i J hs c)).originalChildQuotient _
      (inherited_nonneg g i J L hL x c)) (hχ c)
  have hX : (N₀).toOriginal (A₀) hA₀ (forgetMarking (P₀) (A₀) q) =
      (actualWPStableModuliEquiv g nn (A₀) hg₀ hA₀).symm (toModuli ρ) := by
    rw [hS, ← hq]
    rfl
  refine (Iff.trans ((Iff.of_eq (congrArg (CuspShortest.Least hs L (x.val 0)) hX)).trans
    (CuspAxisTest.read L hs hL _ ρ)) ?_)
  refine Iff.trans ?_ ((pieces_iff hs i J L hL Slices hS x τ).symm.trans
    (Iff.of_eq (congrArg (fun y => y ∈ Set.pi univ (CuspMask.pieces g i J L x)) hy.symm)))
  refine ⟨fun hmin => ?_, fun h => hR x ρ hr hl τ hτ h.1 h.2⟩
  have hSel : CuspParent.Selected L i ρ (E.axis (j 0)) (x.val 0) :=
    ⟨hmin, hl, waist hs i J E j hJ, fun y hd he => hz ρ hq y hd (ht'.symm.trans he)⟩
  exact ⟨CuspParent.inner_tight L i J g x _ _ _ (ht 0) ρ hSel (τ 0) (hτ 0),
    CuspParent.outer_tight L i J g x _ _ _ (ht 1) ρ hSel (τ 1) (hτ 1)⟩

end WP.V5.GenuineChildCut.CuspMerge
end
