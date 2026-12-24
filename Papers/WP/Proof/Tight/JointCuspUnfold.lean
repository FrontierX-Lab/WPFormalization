import Papers.WP.Proof.Tight.JointTightFibre
import Papers.WP.Proof.Local.GenuineCutModuli.ActualPositiveSingletonIntegral
import Papers.WP.Proof.Local.GenuineCutModuli.ActualPositiveOrbitWeight

/-! Physical orbifold orbit weights with an arbitrary measurable marked
test invariant under the unordered cuff stabilizer. The coset count
identifies the desired function on the quotient only almost everywhere. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut.CuspUnfold

open WP WP.External WP.External.HyperbolicPacking WP.V5.Local.Statements
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.CutTree
open WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  {M : GeometricMarkingGroup P} {E : ReferencePants R P g} {L : Fin n → ℝ}
  (B : BorderedWP.InversePrecompositionAction P L M)
  (i : Fin (pantsDimension g n))

local notation "X" => BorderedWP.MarkedClass P L
local notation "K" => MappingClass P M
local notation "b" => (E.axis i).deck
local notation "a" => fun _ : Fin 1 => E.axis i
local notation "H" => referenceOrderedTupleStabilizer M (fun _ : Fin 1 => b)
local notation "T" => referenceOrderedOrientedStabilizer M a
local notation "π" => BorderedWP.forgetMarking P L
local notation "len" x:max => (C.chart x).val.1 i
variable {Y : ReferencePants R P g} {F : BorderedWP.ClassicalFNCoordinates Y L}
  {ν : Measure (BorderedWP.Moduli P L)} (O : BorderedWP.OrbifoldMeasureCharts P F M B ν)

set_option maxHeartbeats 1250000 in
-- Both stabilizer actions on the fixed marked quotient are unfolded in the same atlas.
include O in
theorem orbit_weight [Countable K]
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] :
    ∃ w : X → ℝ≥0∞, Measurable w ∧
      (∀ x, (∑' k : T, w (BorderedWP.move P _ B k.val.val x)) = 1) ∧
      ∀ (t : X → ℝ≥0∞), Measurable t →
        (∀ (k : H) (x : X), t (BorderedWP.move P _ B k.val x) = t x) →
        ∀ u : BorderedWP.Moduli P L → ℝ≥0∞,
        (∀ᵐ z ∂ν, ∀ x, π x = z →
          (∑' c : K ⧸ H, t (BorderedWP.move P _ B c.out⁻¹ x)) = u z) →
        (∫⁻ x, t x * w x ∂BorderedWP.markedFNMeasure F) =
          (Nat.card (H ⧸ T) : ℝ≥0∞) * ∫⁻ z, u z ∂ν := by
  classical
  let _ := B.action
  let _ : Countable H := Subtype.countable
  let _ : Countable (K ⧸ H) := (QuotientGroup.mk_surjective (s := H)).countable
  let _ : Finite (H ⧸ T) := Finite.of_equiv _ (referenceOrderedOrientationEquiv M a l).symm
  let μ := BorderedWP.markedFNMeasure F
  have A : MeasuredOrbitCharts K μ π ν := {
    domain := O.domain
    stabilizer := fun j => BorderedWP.actualStabilizer P L B (O.centre j)
    finite := O.stabilizer_finite
    measurable_domain := fun j => (O.domain_open j).measurableSet
    measurable_image := O.image_measurable
    invariant := O.invariant
    separated := O.separated
    cover := O.cover
    measure_eq := O.measure_eq }
  obtain ⟨σ,hσ,hRight⟩ := BorderedWP.exists_measurable_mixed_marked_section_of_charts P L B F O
  have hπ := BorderedWP.measurable_forgetMarking P L
  have hPres (k : K) : MeasurePreserving (fun x : X => k • x) μ μ := O.marked_invariant k
  obtain ⟨v,hv,hV,hInt⟩ := measuredOrbitCharts_exists_subgroup_weight μ ν π σ hπ hσ hRight
    B.orbit_fibres hPres A H
  obtain ⟨w,hw,hW,hMass⟩ := exists_measurable_finiteIndexOrbit_weight T μ
    (fun k => hPres k.val) v hv hV
  refine ⟨w,hw,hW,?_⟩
  intro t ht hi u hu
  have he : (∫⁻ z, u z ∂ν) =
      ∫⁻ z, ∑' c : K ⧸ H, t (c.out⁻¹ • σ z) ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [hu] with z hz
    exact (hz (σ z) (hRight z)).symm
  rw [he,hInt t ht hi]
  exact hMass t ht hi

end WP.V5.GenuineChildCut.CuspUnfold
namespace WP.V5.GenuineChildCut.CuspUnfold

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
  obtain ⟨E,C,j,F,J,hCut,hMeasure,hLength,hRep,hFibre⟩ :=
    TightFibre.restricted_fibre W₀ Slices D st hg 0 hConn hEuler l L
  refine ⟨E,C,j,F,J,hCut,hMeasure,hLength,hRep,?_⟩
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
  obtain ⟨w,hw,hWeight,hOrbit⟩ := orbit_weight (E:=E) B (j 0)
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

end WP.V5.GenuineChildCut.CuspUnfold
end
