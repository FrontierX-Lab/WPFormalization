import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningShapeFamily
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.LabelledOpeningCells
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPDictionary

/-! The degree-one labelled opening exists measurably on the original
moduli space. This construction uses no WP density assumption. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.CoreMarking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry WP.V5.DenseGeometry
open WP.External WP.External.HyperbolicPacking

namespace WP.V5.CuspOpening

open WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.FiniteForestGeometry
open WP.V5.Brownian.BC.OpeningHead

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry Ψ}
  {H : HyperbolicCurveGeometry G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {N : ℕ} {hs : WP.Stable 0 (N + 2)} {W : ClassicalWPTypeSource B 0 (N + 2) hs}
  (J : ClassicalBorderedTypeSource W) {L : ℝ} (hL : 0 < L)

/-- The marked image is the literal opening of this ordered tree, and
its peripheral classes are those of the given original labels. -/
def PositiveDegreeOneOpeningGeometry (i : ActualFiniteWPLabelledShape N)
    (y : ActualFiniteWPStrictShapeCell i)
    (X : G.Moduli 0 (N + 2) (oneBoundaryLengths (N + 2) L)) : Prop :=
  let t : StrictFiniteTree 0 := ⟨⟨i.1.val,y.val⟩,y.property⟩
  let S := actualFiniteWPNormalizedGeometrySource.realize t
  let d := openingStrength L
  let hd := (openingStrength_pos hL).le
  ∃ η : BorderedWP.MarkedRepresentation W.referencePeripheral
      (oneBoundaryLengths (N + 2) L),
    J.toOriginal _ (oneBoundaryLengths_nonneg _ _ hL.le) (BorderedWP.toModuli η) = X ∧
    η.val.hom.range = (openingFoldSurfaceGroup S.geometry.atlas d hd).val.group ∧
    ∀ j, ∃ b : Deck (openingOldReference S).val,
      η.val.hom (W.referencePeripheral.generator j) =
        (openingFoldRepresentation S d hd).hom
          (b * S.cusps.peripheral.generator
            (Fin.cast (congrArg (fun n => n + 2) i.1.property.symm) (labelMap N i.2 j)) * b⁻¹)

set_option maxHeartbeats 1400000 in
-- The source and target representations have two different reference groups.
/-- Measurable degree-one Glue on each labelled strict angle cell. -/
theorem exists_actual_opened_angle_cell (i : ActualFiniteWPLabelledShape N) :
    ∃ f : ActualFiniteWPStrictShapeCell i →
        G.Moduli 0 (N + 2) (oneBoundaryLengths (N + 2) L),
      Measurable f ∧ ∀ y, PositiveDegreeOneOpeningGeometry J hL i y (f y) := by
  classical
  by_cases hx : Nonempty (ActualFiniteWPStrictShapeCell i)
  · rcases i with ⟨⟨s,rfl⟩,p⟩
    obtain ⟨x⟩ := hx
    let R := actualFiniteWPNormalizedRealization ⟨⟨s,x.val⟩,x.property⟩
    let S (y : {y : Coordinates s // StrictAdmissible 0 s y}) :=
      actualFiniteWPNormalizedRealization ⟨⟨s,y.val⟩,y.property⟩
    obtain ⟨E,f,hf,hLabels,hF⟩ := exists_positive_marked_shape_family x.val x.property
      (fun _ => inferInstance) R S W p hL
    let π := J.toOriginal _ (oneBoundaryLengths_nonneg (s.numLeaves + 2) L hL.le)
    have hπ : Continuous (fun η : BorderedWP.MarkedRepresentation W.referencePeripheral
        (oneBoundaryLengths (s.numLeaves + 2) L) => BorderedWP.toModuli η) := continuous_quot_mk
    refine ⟨fun y => π (BorderedWP.toModuli (f y)),π.measurable.comp (hπ.comp hf).measurable,
      fun y => ⟨f y,rfl,(hF y).2,fun j => ?_⟩⟩
    let K := actualFiniteCommonShapeDeckChange x.val y.val R.val (S y).val
    have hP := actual_finite_common_shape_deck_change_peripherals x.property y.property R (S y)
      (labelMap s.numLeaves p j)
    obtain ⟨c,hc'⟩ := isConj_iff.mp (hLabels j).symm
    have he := congrArg K hc'
    rw [map_mul,map_mul,map_inv] at he
    refine ⟨K c,?_⟩
    rw [(hF y).1]
    apply congrArg (openingFoldRepresentation (S y).val (openingStrength L)
      (openingStrength_pos hL).le).hom
    change K _ = K c * (S y).val.cusps.peripheral.generator (labelMap s.numLeaves p j) * _
    rw [← he]
    exact congrArg (fun b => K c * b * (K c)⁻¹) hP
  · let f (y : ActualFiniteWPStrictShapeCell i) :
        G.Moduli 0 (N + 2) (oneBoundaryLengths (N + 2) L) := (hx ⟨y⟩).elim
    refine ⟨f,?_,fun y => (hx ⟨y⟩).elim⟩
    intro U _
    rw [show f ⁻¹' U = ∅ from eq_empty_iff_forall_notMem.mpr (fun y _ => hx ⟨y⟩)]
    exact MeasurableSet.empty

/-- The full original WP map is measurable on every literal strict labelled
cell of the old dictionary. Values outside this support are immaterial. -/
theorem exists_actual_measurable_degree_one_opening (hN : 1 ≤ N) :
    ∃ decode : FiniteTree × Equiv.Perm (Fin N) →
        G.Moduli 0 (N + 2) (oneBoundaryLengths (N + 2) L),
      Measurable decode ∧ Measurable (decode ∘ (actualFiniteWPDictionary W).encode) ∧
      ∀ i y, PositiveDegreeOneOpeningGeometry J hL i y
        (decode (actualFiniteWPLabelledShapeCode i y)) := by
  choose f hm hg using exists_actual_opened_angle_cell J hL
  let g (q : Σ i : ActualFiniteWPLabelledShape N, ActualFiniteWPStrictShapeCell i) :=
    f q.1 q.2
  have hM : Measurable g := WP.V5.BC.measurable_sigma_sections _ hm
  have hPos : 0 < (G.wpMeasure 0 (N + 2) (oneBoundaryLengths (N + 2) L) univ).toReal :=
    (WP.V5.CoefficientsVolume.actual_cusp_volume_positive Ψ G 0 (N + 2) hs (by omega)).trans_le
      (htsphere_boundary_volume_proved Ψ G (N + 2) (by omega) _
        (oneBoundaryLengths_nonneg _ _ hL.le)).1
  have hne : Nonempty (G.Moduli 0 (N + 2) (oneBoundaryLengths (N + 2) L)) := by
    by_contra h
    have hu : (univ : Set (G.Moduli 0 (N + 2) (oneBoundaryLengths (N + 2) L))) = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun x _ => h ⟨x⟩)
    rw [hu,measure_empty,ENNReal.toReal_zero] at hPos
    exact lt_irrefl _ hPos
  obtain ⟨decode,hD,hE⟩ :=
    (strict_opening_code_embedding N).exists_measurable_extend hM (fun _ => hne)
  refine ⟨decode,hD,hD.comp (actualFiniteWPDictionary W).measurable_encode,fun i y => ?_⟩
  have he : decode (actualFiniteWPLabelledShapeCode i y) = f i y := congrFun hE ⟨i,y⟩
  rw [he]
  exact hg i y

end WP.V5.CuspOpening
