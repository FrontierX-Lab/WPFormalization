import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPMarkedLocalDensity
import Papers.WP.Proof.Local.BorderedWP.Coordinates
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OrbifoldAtlasOverlap
import Papers.WP.Proof.Local.GenuineCutModuli.ActualChildMarkedChartSection
import Papers.WP.Proof.Local.BorderedSource.SliceSource
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningActualPositiveCells
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPFlatAngleMeasure
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPLabelledShapeCells
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootTv.Borel

/-! Local marked density for the mixed-end chart. Both marked FN measures
are defined by pushforward from exactly the same positive-coordinate
volume. This only uses the common marked coordinate domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped ENNReal Topology
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common

local notation "I(" g ", " n ")" => Fin (pantsDimension g n)
local notation "FlatFN(" g ", " n ")" => ((I(g, n) ⊕ I(g, n)) → ℝ)
local notation "FlatBC(" s ")" => ((Fin 2 × Fin (BinaryTree.numNodes s)) → ℝ)

/-- The physical signed cuff contractions determine the full mixed-end
marked chart measure on any open patch of a fixed strict angle shape. -/
theorem positive_opening_marked_local_density {R : CofiniteSurfaceGroup} {g n : ℕ}
    {P : PeripheralSystem R.val n} {D : ReferencePants R P g} {L : Fin n → ℝ}
    (A : ClassicalFNCoordinates D) (F : BorderedWP.ClassicalFNCoordinates D L)
    (s : Shape) (e : (I(g, n) ⊕ I(g, n)) ≃ Fin 2 × Fin s.numNodes)
    (H : OpenPartialHomeomorph FlatBC(s) (FNCoordinateSpace g n))
    (O : Set FlatBC(s)) (hO : IsOpen O) (hHO : O ⊆ H.source)
    (hPos : ∀ z ∈ O, ∀ i, 0 < (H z).1 i)
    (hPoint : ∀ z ∈ O,
      ∃ (K : OpenPartialHomeomorph FlatBC(s) (FNCoordinateSpace g n))
        (G : FlatBC(s) ≃L[ℝ] FNCoordinateSpace g n)
        (V : I(g, n) → FlatBC(s)) (ε : I(g, n) → ℝ),
        (H : FlatBC(s) → FNCoordinateSpace g n) = K ∧ z ∈ K.source ∧
        HasStrictFDerivAt K.symm (G.symm : FNCoordinateSpace g n →L[ℝ] FlatBC(s)) (H z) ∧
        (∀ i, (ε i = 1 ∨ ε i = -1) ∧ G (V i) = (0, Pi.single i 1)) ∧
        ∀ i v, (actualOriginLogLambdaMatrix (Fin s.numNodes)).toBilin' (V i) v =
          -ε i * (G v).1 i) :
    let U := {m : BorderedWP.MarkedClass P L | (F.chart m).val ∈ H '' O}
    ((BorderedWP.markedFNMeasure F).restrict U).map (fun m => H.symm (F.chart m).val) =
      (2 : ℝ≥0∞)^s.numNodes • volume.restrict O := by
  intro U
  let eF := F.chart.trans A.chart.symm
  have hMap : (BorderedWP.markedFNMeasure F).map eF = markedFNMeasure A := by
    unfold BorderedWP.markedFNMeasure markedFNMeasure
    rw [Measure.map_map eF.continuous.measurable F.chart.symm.continuous.measurable]
    have h : eF ∘ F.chart.symm = A.chart.symm := by
      funext x
      exact congrArg A.chart.symm (F.chart.apply_symm_apply x)
    rw [h]
  let V := {m : MarkedClass P | (A.chart m).val ∈ H '' O}
  have hOpen : IsOpen (H '' O) := (H.isOpen_image_iff_of_subset_source hHO).2 hO
  have hV : MeasurableSet V := (hOpen.preimage
    (continuous_subtype_val.comp A.chart.continuous)).measurableSet
  have he (m : BorderedWP.MarkedClass P L) : A.chart (eF m) = F.chart m :=
    A.chart.apply_symm_apply _
  have hPre : eF ⁻¹' V = U := by
    ext m
    change (A.chart (eF m)).val ∈ H '' O ↔ (F.chart m).val ∈ H '' O
    rw [he]
  have hRV : (markedFNMeasure A).restrict V =
      ((BorderedWP.markedFNMeasure F).restrict U).map eF := by
    rw [← hMap,Measure.restrict_map eF.continuous.measurable hV,hPre]
  let ψ := fun m : MarkedClass P => H.symm (A.chart m).val
  have hCont : ContinuousOn ψ V := by
    apply H.symm.continuousOn.comp
      (continuous_subtype_val.comp A.chart.continuous).continuousOn
    intro m hm
    obtain ⟨z,hz,heq⟩ := hm
    change (A.chart m).val ∈ H.target
    rw [← heq]
    exact H.map_source (hHO hz)
  have hMeas : AEMeasurable ψ (((BorderedWP.markedFNMeasure F).restrict U).map eF) := by
    rw [← hRV]
    exact hCont.aemeasurable hV
  have hEq : (fun m => H.symm (F.chart m).val) = ψ ∘ eF := by
    funext m
    change _ = H.symm (A.chart (eF m)).val
    rw [he]
  rw [hEq,← AEMeasurable.map_map_of_aemeasurable hMeas
    eF.continuous.measurable.aemeasurable,← hRV]
  exact actual_finite_wp_marked_local_density A s e H O hO hHO hPos hPoint

end WP.V5.Brownian.BC.FiniteForestGeometry

end

/-! Free mixed-end chart descent. No single global orbifold chart is
needed. The actual finite sheet count cancels on each measured patch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.BoundaryRelabelProposal

namespace WP.V5.Local.BorderedWP

set_option maxHeartbeats 1300000 in
-- Compare both marked restrictions on each of the countable orbifold charts.
/-- On any measurable subset disjoint from all nontrivial marking translates,
the actual quotient measure equals the pushforward of marked FN volume. -/
theorem mixed_opening_free_quotient {R : CofiniteSurfaceGroup} {g n : ℕ}
    (P : FN.PeripheralSystem R.val n) {D : FN.ReferencePants R P g} {L : Fin n → ℝ}
    (F : ClassicalFNCoordinates D L) (M : WPSource.GeometricMarkingGroup P)
    (C : InversePrecompositionAction P L M) (μ : Measure (Moduli P L))
    (O : OrbifoldMeasureCharts P F M C μ)
    (V : Set (MarkedClass P L)) (hV : MeasurableSet V)
    (hSep : ∀ a : WPSource.MappingClass P M, a ≠ 1 → Disjoint (move P L C a '' V) V) :
    let q := forgetMarking P L
    MeasurableSet (q '' V) ∧ InjOn q V ∧
      μ.restrict (q '' V) = ((markedFNMeasure F).restrict V).map q := by
  intro q
  classical
  let X := MarkedClass P L
  let K := WPSource.MappingClass P M
  let m := markedFNMeasure F
  let U := q '' V
  let : MulAction K X := C.action
  let : SecondCountableTopology X := F.chart.isEmbedding.secondCountableTopology
  let : Finite (actualStabilizer P L C (O.centre 0)) := O.stabilizer_finite 0
  let : Countable K :=
    orbitChart_group_countable C.continuous (O.domain 0) (O.domain_open 0)
      ⟨O.centre 0,O.centre_mem 0⟩ _ (O.invariant 0) (O.separated 0)
  let I : Subgroup K := ⊥
  let : Finite I := inferInstance
  have hq : Measurable q := measurable_forgetMarking P L
  have hFib (x y : X) : q x = q y ↔ ∃ a : K, a • x = y := C.orbit_fibres x y
  have hInj : InjOn q V := by
    intro x hx y hy he
    obtain ⟨a,ha⟩ := (hFib x y).mp he
    by_cases ho : a = 1
    · simpa only [ho,one_smul] using ha
    · exact False.elim (disjoint_left.mp (hSep a ho) ⟨x,hx,ha⟩ hy)
  have hM : MeasurableSet U := by
    let : PolishSpace (FN.PositiveFNDomain g n) := (FN.fnPositiveCone_open g n).polishSpace
    let : PolishSpace X := F.chart.isClosedEmbedding.polishSpace
    let _ := countablySeparated_mixed_moduli_of_charts P L C F O
    exact hV.image_of_measurable_injOn hq hInj
  refine ⟨hM,hInj,?_⟩
  have hIInv (a : I) : (fun x : X => a.val • x) '' V = V := by
    have ha : a.val = 1 := Subgroup.mem_bot.mp a.property
    simp [ha]
  have hISep (a : K) (ha : a ∉ I) : Disjoint ((fun x : X => a • x) '' V) V :=
    hSep a (fun h => ha (Subgroup.mem_bot.mpr h))
  apply Measure.ext_of_iUnion_eq_univ O.cover
  intro k
  let T := O.domain k
  let J := actualStabilizer P L C (O.centre k)
  let : Finite J := O.stabilizer_finite k
  have hJ₀ : (Nat.card J : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hJf : (Nat.card J : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hT : MeasurableSet (q '' T) := O.image_measurable k
  ext S hS
  let A := S ∩ q '' T
  have hA : MeasurableSet A := hS.inter hT
  have hAU : MeasurableSet (A ∩ U) := hA.inter hM
  have hSub : A ∩ U ⊆ (q '' T) ∩ (q '' V) := fun _ h => ⟨h.1.2,h.2⟩
  have ho := orbitChart_overlapMass m q hq hFib O.marked_invariant T V
    (O.domain_open k).measurableSet hV J I (O.invariant k) (O.separated k) hIInv hISep
    (A ∩ U) hAU hSub
  have hIC : Nat.card I = 1 := Nat.card_unique
  rw [hIC,Nat.cast_one,one_mul] at ho
  have hRight : V ∩ q ⁻¹' (A ∩ U) = V ∩ q ⁻¹' A := by
    ext x
    exact ⟨fun hx => ⟨hx.1,hx.2.1⟩,fun hx => ⟨hx.1,hx.2,⟨x,hx.1,rfl⟩⟩⟩
  rw [Measure.restrict_apply hS,Measure.restrict_apply hS]
  change (μ.restrict U) A = ((m.restrict V).map q) A
  rw [Measure.restrict_apply hA,Measure.map_apply hq hA,Measure.restrict_apply (hq hA)]
  have hLoc := congrArg (fun ν : Measure (Moduli P L) => ν (A ∩ U)) (O.measure_eq k)
  change (μ.restrict (q '' T)) (A ∩ U) =
    ((Nat.card J : ℝ≥0∞)⁻¹ • ((m.restrict T).map q)) (A ∩ U) at hLoc
  rw [Measure.restrict_apply hAU,Measure.smul_apply,Measure.map_apply hq hAU,
    Measure.restrict_apply (hq hAU),inter_eq_left.mpr (fun _ h => h.1.2),
    smul_eq_mul,inter_comm _ T,ho,hRight,← mul_assoc,ENNReal.inv_mul_cancel hJ₀ hJf,
    one_mul,inter_comm V] at hLoc
  exact hLoc

end WP.V5.Local.BorderedWP

end

/-! The mixed-end marked density descends to the actual original WP law
on the degree-one event, using the true finite-orbit multiplicities. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry WP.V5.DenseGeometry
open WP.External WP.External.HyperbolicPacking

namespace WP.V5.CuspOpening

open WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.FiniteForestGeometry

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry Ψ}
  {H : HyperbolicCurveGeometry G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {N : ℕ} {hs : WP.Stable 0 (N + 2)} {W : ClassicalWPTypeSource B 0 (N + 2) hs}
  (J : ClassicalBorderedTypeSource W) {L : ℝ} (hL : 0 < L)

set_option maxHeartbeats 1500000 in
-- Each marked chart is projected to the auxiliary quotient and then to the original WP geometry.
/-- The two remaining geometric inputs may be checked entirely in the
marked fixed-length slice. One is separation of marked translates and
the other is the local angle density in the physical FN coordinates. -/
theorem opening_mixture_from_marked_cells (hN : 1 ≤ N)
    (chart : ∀ i : ActualFiniteWPLabelledShape N, ActualFiniteWPStrictShapeCell i →
      BorderedWP.MarkedClass W.referencePeripheral (oneBoundaryLengths (N + 2) L))
    (hm : ∀ i, MeasurableEmbedding (chart i))
    (hGeom : ∀ i y, PositiveDegreeOneOpeningGeometry J hL i y
      (J.toOriginal _ (oneBoundaryLengths_nonneg _ _ hL.le)
        (BorderedWP.forgetMarking _ _ (chart i y))))
    (hSep : ∀ i j (a : WPSource.MappingClass W.referencePeripheral W.markingGroup),
      (a ≠ 1 ∨ i ≠ j) →
      Disjoint (BorderedWP.move _ _
        (J.family.action _ (oneBoundaryLengths_nonneg (N + 2) L hL.le)) a '' range (chart i))
        (range (chart j)))
    (hDensity : ∀ i, (BorderedWP.markedFNMeasure
      (J.family.coordinates _ (oneBoundaryLengths_nonneg (N + 2) L hL.le))).restrict
        (range (chart i)) =
          (labelledChartConstant N • actualFiniteWPStrictShapeCellMeasure i).map (chart i)) :
    let D := actualFiniteWPDictionary W
    let l := oneBoundaryLengths (N + 2) L
    let p := cuspVolume G 0 (N + 2) / wpVolume G 0 (N + 2) l
    ∃ decode : FiniteTree × Equiv.Perm (Fin N) → G.Moduli 0 (N + 2) l,
      Measurable decode ∧ Measurable (decode ∘ D.encode) ∧
      (∀ i y, PositiveDegreeOneOpeningGeometry J hL i y
        (decode (actualFiniteWPLabelledShapeCode i y))) ∧
      0 ≤ 1 - p ∧ 1 - p ≤ L ^ 2 / 16 ∧
      ∃ R : Measure (G.Moduli 0 (N + 2) l), IsProbabilityMeasure R ∧
        oneBoundaryWPProbability G (N + 2) L =
          ENNReal.ofReal p • Measure.map (decode ∘ D.encode) (wpProbability G 0 (N + 2)) +
            ENNReal.ofReal (1 - p) • R := by
  intro D l p
  let hl := oneBoundaryLengths_nonneg (N + 2) L hL.le
  let E := J.toOriginal l hl
  let q := BorderedWP.forgetMarking W.referencePeripheral l
  let C := J.family.action l hl
  let μ := J.family.measure l hl
  let F := J.family.coordinates l hl
  let φ (i : ActualFiniteWPLabelledShape N) := E ∘ q ∘ chart i
  have hq : Measurable q := BorderedWP.measurable_forgetMarking _ _
  have hφ (i : ActualFiniteWPLabelledShape N) : Measurable (φ i) :=
    E.measurable.comp (hq.comp (hm i).measurable)
  have hQuot (i : ActualFiniteWPLabelledShape N) :=
    BorderedWP.mixed_opening_free_quotient W.referencePeripheral F W.markingGroup C μ
      (J.family.charts l hl) (range (chart i)) (hm i).measurableSet_range
        (fun a ha => hSep i i a (.inl ha))
  have hImg (i : ActualFiniteWPLabelledShape N) :
      range (φ i) = E '' (q '' range (chart i)) := by
    unfold φ
    rw [range_comp,range_comp]
  have hRange (i : ActualFiniteWPLabelledShape N) : MeasurableSet (range (φ i)) := by
    rw [hImg]
    exact E.measurableEmbedding.measurableSet_image.mpr (hQuot i).1
  have hDis : Pairwise (fun i j => Disjoint (range (φ i)) (range (φ j))) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro z ⟨x,rfl⟩ ⟨y,hy⟩
    obtain ⟨a,ha⟩ := (C.orbit_fibres (chart i x) (chart j y)).mp (E.injective hy.symm)
    exact disjoint_left.mp (hSep i j a (.inr hij)) ⟨chart i x,⟨x,rfl⟩,ha⟩ ⟨y,rfl⟩
  have hμ (i : ActualFiniteWPLabelledShape N) :
      (G.wpMeasure 0 (N + 2) l).restrict (range (φ i)) =
        (labelledChartConstant N • actualFiniteWPStrictShapeCellMeasure i).map (φ i) := by
    have hPre : E ⁻¹' range (φ i) = q '' range (chart i) := by
      rw [hImg,preimage_image_eq _ E.injective]
    have hMap : μ.map E = G.wpMeasure 0 (N + 2) l := J.measure_map l hl
    rw [← hMap,Measure.restrict_map E.measurable (hRange i),hPre,(hQuot i).2.2,hDensity i,
      Measure.map_map hq (hm i).measurable,Measure.map_map E.measurable
        (hq.comp (hm i).measurable)]
  obtain ⟨decode,hM,hEq,_,_,h0,hB,hLaw⟩ :=
    opening_mixture_of_labelled_cells D hN hL.le φ hφ hRange hDis hμ
  refine ⟨decode,hM,hM.comp D.measurable_encode,?_,h0,hB,hLaw⟩
  intro i y
  rw [hEq]
  exact hGeom i y

end WP.V5.CuspOpening

end

/-! Recover the mixed marked WP density directly from the physical cuff
twist contractions. No marked or unmarked measure comparison is assumed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common

local notation "Flat(" s ")" => ((Fin 2 × Fin (BinaryTree.numNodes s)) → ℝ)
local notation "I(" n ")" => Fin (pantsDimension 0 (n + 2))

def openingAngleLog {N : ℕ} (i : ActualFiniteWPLabelledShape N)
    (x : ActualFiniteWPStrictShapeCell i) : Flat(i.1.val) :=
  actualFiniteWPLogPairFlat i.1.val (bcFiniteForestLogLambdaRatios i.1.val x.val)

/-- The literal strict angles, flattened in log-ratio coordinates, have
the restricted Lebesgue measure on their open image. -/
theorem opening_angle_log_volume {N : ℕ} (i : ActualFiniteWPLabelledShape N) :
    Measurable (openingAngleLog i) ∧ IsOpen (range (openingAngleLog i)) ∧
      (actualFiniteWPStrictShapeCellMeasure i).map (openingAngleLog i) =
        volume.restrict (range (openingAngleLog i)) := by
  let s := i.1.val
  let L := actualFiniteWPLogPairFlat s
  let r := L ∘ bcFiniteForestLogLambdaRatios s
  let U := {x : Coordinates s | StrictAdmissible 0 s x}
  have hr : Measurable r := (actual_finite_wp_log_pair_flat_measurePreserving s).measurable.comp
    (measurable_bc_finite_forest_log_lambda_ratios s)
  have he : range (openingAngleLog i) = r '' U := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  refine ⟨hr.comp measurable_subtype_coe,?_,?_⟩
  · rw [he,show r = L ∘ bcFiniteForestLogLambdaRatios s from rfl,image_comp]
    exact L.toHomeomorph.isOpenMap _ (isOpen_actual_finite_shape_log_ratios s)
  · change (actualFiniteWPStrictShapeCellMeasure i).map (r ∘ Subtype.val) = _
    rw [← Measure.map_map hr measurable_subtype_coe,actual_finite_wp_strict_shape_cell_map,he]
    exact actual_finite_wp_flat_log_ratio_pushforward s

variable {N : ℕ} {R : CofiniteSurfaceGroup}
  {P : PeripheralSystem R.val (N + 2)} {D : ReferencePants R P 0}
  {L : Fin (N + 2) → ℝ}

/-- The fixed physical FN readout and its signed twist columns, without
measure hypotheses or conclusions. -/
def OpeningCuffReadout (F : BorderedWP.ClassicalFNCoordinates D L)
    (i : ActualFiniteWPLabelledShape N)
    (chart : ActualFiniteWPStrictShapeCell i → BorderedWP.MarkedClass P L) : Prop :=
  ∃ H : OpenPartialHomeomorph Flat(i.1.val) (FNCoordinateSpace 0 (N + 2)),
    (∀ y, openingAngleLog i y ∈ H.source ∧
      (F.chart (chart y)).val = H (openingAngleLog i y)) ∧
    ∀ z ∈ range (openingAngleLog i),
      ∃ (G : Flat(i.1.val) ≃L[ℝ] FNCoordinateSpace 0 (N + 2))
        (V : I(N) → Flat(i.1.val)) (ε : I(N) → ℝ),
        HasStrictFDerivAt H.symm (G.symm : FNCoordinateSpace 0 (N + 2) →L[ℝ] Flat(i.1.val))
          (H z) ∧
        (∀ j, (ε j = 1 ∨ ε j = -1) ∧ G (V j) = (0, Pi.single j 1)) ∧
        ∀ j v, (actualOriginLogLambdaMatrix (Fin i.1.val.numNodes)).toBilin' (V j) v =
          -ε j * (G v).1 j

set_option maxHeartbeats 1500000 in
-- Both the original flattened log-ratios and the mixed chart carry dependent dimensions.
/-- Physical readout implies the marked measure of every labelled angular cell. -/
theorem opening_marked_angle_law (A : ClassicalFNCoordinates D)
    (F : BorderedWP.ClassicalFNCoordinates D L) (i : ActualFiniteWPLabelledShape N)
    (chart : ActualFiniteWPStrictShapeCell i → BorderedWP.MarkedClass P L)
    (h : OpeningCuffReadout F i chart) :
    MeasurableEmbedding chart ∧
      (BorderedWP.markedFNMeasure F).restrict (range chart) =
      (labelledChartConstant N • actualFiniteWPStrictShapeCellMeasure i).map chart := by
  classical
  obtain ⟨H,hRead,hPoint⟩ := h
  let s := i.1.val
  let O := range (openingAngleLog i)
  let μ := BorderedWP.markedFNMeasure F
  let U := {m : BorderedWP.MarkedClass P L | (F.chart m).val ∈ H '' O}
  have hN : N = s.numNodes + 1 := by
    have hSize (t : Shape) : t.numLeaves = t.numNodes + 1 := by
      induction t with
      | nil => rfl
      | node a l r hl hr => simp only [BinaryTree.numLeaves,BinaryTree.numNodes,hl,hr]; omega
    exact i.1.property.symm.trans (hSize s)
  have hCount : pantsDimension 0 (N + 2) = s.numNodes := by
    simp only [pantsDimension]
    omega
  let e : (I(N) ⊕ I(N)) ≃ Fin 2 × Fin s.numNodes :=
    Fintype.equivOfCardEq (by simp [hCount,two_mul])
  obtain ⟨hr,hO,hVol⟩ := opening_angle_log_volume i
  have hSub : O ⊆ H.source := by
    rintro z ⟨x,rfl⟩
    exact (hRead x).1
  have hPos (z : Flat(s)) (hz : z ∈ O) : H z ∈ fnPositiveCone 0 (N + 2) := by
    obtain ⟨x,rfl⟩ := hz
    rw [← (hRead x).2]
    exact (F.chart (chart x)).property
  have hU : IsOpen U := ((H.isOpen_image_iff_of_subset_source hSub).mpr hO).preimage
    (continuous_subtype_val.comp F.chart.continuous)
  have he : range chart = U := by
    ext m
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,⟨x,rfl⟩,(hRead x).2.symm⟩
    · rintro ⟨_,⟨x,rfl⟩,hx⟩
      exact ⟨x,F.chart.injective (Subtype.ext ((hRead x).2.trans hx))⟩
  have hM := positive_opening_marked_local_density A F s e H O hO hSub hPos (by
    intro z hz
    obtain ⟨G,V,ε,hG,hV,hPair⟩ := hPoint z hz
    exact ⟨H,G,V,ε,rfl,hSub hz,hG,hV,hPair⟩)
  let ψ := fun m => H.symm (F.chart m).val
  have hψ : AEMeasurable ψ (μ.restrict U) := by
    apply ContinuousOn.aemeasurable _ hU.measurableSet
    apply H.symm.continuousOn.comp (continuous_subtype_val.comp F.chart.continuous).continuousOn
    rintro m ⟨z,hz,hz'⟩
    change (F.chart m).val ∈ H.target
    rw [← hz']
    exact H.map_source (hSub hz)
  let u (z : O) := F.chart.symm ⟨H z.val,hPos z.val z.property⟩
  have hu : Continuous u := by
    apply F.chart.symm.continuous.comp
    apply Continuous.subtype_mk
    exact continuousOn_iff_continuous_domRestrict.mp (H.continuousOn.mono hSub)
  have hne : Nonempty (BorderedWP.MarkedClass P L) :=
    ⟨F.chart.symm ⟨(fun _ => 1,fun _ => 0),fun _ => zero_lt_one⟩⟩
  obtain ⟨g,hg,hgu⟩ := (MeasurableEmbedding.subtype_coe hO.measurableSet).exists_measurable_extend
    hu.measurable (fun _ => hne)
  have hChart : g ∘ openingAngleLog i = chart := by
    funext x
    have hu' : g (openingAngleLog i x) = u ⟨_,⟨x,rfl⟩⟩ := congrFun hgu ⟨_,⟨x,rfl⟩⟩
    rw [Function.comp_apply,hu']
    exact F.chart.symm_apply_eq.mpr (Subtype.ext (hRead x).2.symm)
  have hInverse : g ∘ ψ =ᵐ[μ.restrict U] id := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with m hm
    rw [← he] at hm
    obtain ⟨x,rfl⟩ := hm
    change g (H.symm (F.chart (chart x)).val) = chart x
    rw [(hRead x).2,H.left_inv (hRead x).1]
    exact congrFun hChart x
  have hOut := congrArg (Measure.map g) hM
  change ((μ.restrict U).map ψ).map g = ((2 : ℝ≥0∞) ^ s.numNodes • volume.restrict O).map g at hOut
  have hc : labelledChartConstant N = (2 : ℝ≥0∞) ^ s.numNodes := by
    simp only [labelledChartConstant,hN,Nat.add_sub_cancel]
  rw [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hψ,Measure.map_congr hInverse,
    Measure.map_id,← hc,Measure.map_smul _ hg.aemeasurable,← hVol,Measure.map_map hg hr,
    hChart] at hOut
  have hm : Measurable chart := hChart ▸ hg.comp hr
  have hi : Function.Injective chart := by
    intro x y heq
    have hh : H (openingAngleLog i x) = H (openingAngleLog i y) := by
      rw [← (hRead x).2,← (hRead y).2,heq]
    have hLog := H.injOn (hRead x).1 (hRead y).1 hh
    have hR : bcFiniteForestLogLambdaRatios s x.val = bcFiniteForestLogLambdaRatios s y.val :=
      (actualFiniteWPLogPairFlat s).injective hLog
    apply Subtype.ext
    funext j
    exact actual_bc_angle_log_ratios_injOn (actual_bc_strict_node_angles s 0 _ x.property j)
      (actual_bc_strict_node_angles s 0 _ y.property j) (congrFun hR j)
  let : StandardBorelSpace (ActualFiniteWPStrictShapeCell i) :=
    (CyclicReroot.measurableSet_strictAdmissible s 0).standardBorel
  let : PolishSpace (PositiveFNDomain 0 (N + 2)) := (fnPositiveCone_open _ _).polishSpace
  let : PolishSpace (BorderedWP.MarkedClass P L) := F.chart.isClosedEmbedding.polishSpace
  refine ⟨hm.measurableEmbedding hi,?_⟩
  rw [he,Measure.map_smul _ hm.aemeasurable]
  exact hOut

end WP.V5.Brownian.BC.FiniteForestGeometry

end

/-! The two geometric conditions sufficient for (O.1) on an actual
continuous family of labelled positive lifts. No measure hypotheses. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal MatrixGroups UpperHalfPlane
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

set_option maxHeartbeats 1400000 in
-- The source and target representations have two different reference groups.
/-- Continuous marked degree-one Glue on each labelled strict angle cell. -/
theorem exists_continuous_opened_marked_cell (i : ActualFiniteWPLabelledShape N) :
    ∃ f : ActualFiniteWPStrictShapeCell i →
        BorderedWP.MarkedClass W.referencePeripheral (oneBoundaryLengths (N + 2) L),
      Continuous f ∧ ∀ y, PositiveDegreeOneOpeningGeometry J hL i y
        (J.toOriginal _ (oneBoundaryLengths_nonneg _ _ hL.le)
          (BorderedWP.forgetMarking _ _ (f y))) := by
  classical
  by_cases hx : Nonempty (ActualFiniteWPStrictShapeCell i)
  · rcases i with ⟨⟨s,rfl⟩,p⟩
    obtain ⟨x⟩ := hx
    let R := actualFiniteWPNormalizedRealization ⟨⟨s,x.val⟩,x.property⟩
    let S (y : {y : Coordinates s // StrictAdmissible 0 s y}) :=
      actualFiniteWPNormalizedRealization ⟨⟨s,y.val⟩,y.property⟩
    obtain ⟨E,f,hf,hLabels,hF⟩ := exists_positive_marked_shape_family x.val x.property
      (fun _ => inferInstance) R S W p hL
    have hπ : Continuous (fun η : BorderedWP.MarkedRepresentation W.referencePeripheral
        (oneBoundaryLengths (s.numLeaves + 2) L) => BorderedWP.toMarkedClass η) :=
      continuous_quot_mk
    refine ⟨fun y => BorderedWP.toMarkedClass (f y),hπ.comp hf,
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
        BorderedWP.MarkedClass W.referencePeripheral (oneBoundaryLengths (N + 2) L) := (hx ⟨y⟩).elim
    refine ⟨f,?_,fun y => (hx ⟨y⟩).elim⟩
    exact continuous_iff_continuousAt.mpr (fun y => (hx ⟨y⟩).elim)

/-- A concrete continuous marked family exists, and the remaining
checks are free translates and a signed physical FN readout. -/
theorem opening_mixture_from_physical_cuffs (hN : 1 ≤ N) :
    ∃ chart : ∀ i : ActualFiniteWPLabelledShape N, ActualFiniteWPStrictShapeCell i →
      BorderedWP.MarkedClass W.referencePeripheral (oneBoundaryLengths (N + 2) L),
      (∀ i, Continuous (chart i)) ∧
      (∀ i y, PositiveDegreeOneOpeningGeometry J hL i y
        (J.toOriginal _ (oneBoundaryLengths_nonneg _ _ hL.le)
          (BorderedWP.forgetMarking _ _ (chart i y)))) ∧
      ((∀ i j (a : WPSource.MappingClass W.referencePeripheral W.markingGroup),
        (a ≠ 1 ∨ i ≠ j) →
        Disjoint (BorderedWP.move _ _
          (J.family.action _ (oneBoundaryLengths_nonneg (N + 2) L hL.le)) a '' range (chart i))
          (range (chart j))) →
      (∀ i, OpeningCuffReadout
        (J.family.coordinates _ (oneBoundaryLengths_nonneg (N + 2) L hL.le)) i (chart i)) →
      let D := actualFiniteWPDictionary W
      let l := oneBoundaryLengths (N + 2) L
      let p := cuspVolume G 0 (N + 2) / wpVolume G 0 (N + 2) l
      ∃ decode : FiniteTree × Equiv.Perm (Fin N) → G.Moduli 0 (N + 2) l,
        Measurable decode ∧ Measurable (decode ∘ D.encode) ∧
        (∀ i y, PositiveDegreeOneOpeningGeometry J hL i y
          (decode (actualFiniteWPLabelledShapeCode i y))) ∧
        0 ≤ 1 - p ∧ 1 - p ≤ L ^ 2 / 16 ∧
        ∃ R : Measure (G.Moduli 0 (N + 2) l), IsProbabilityMeasure R ∧
          oneBoundaryWPProbability G (N + 2) L =
            ENNReal.ofReal p • Measure.map (decode ∘ D.encode) (wpProbability G 0 (N + 2)) +
              ENNReal.ofReal (1 - p) • R) := by
  choose chart hCont hGeom using exists_continuous_opened_marked_cell J hL
  refine ⟨chart,hCont,hGeom,?_⟩
  intro hSep hRead
  have hm (i : ActualFiniteWPLabelledShape N) :=
    opening_marked_angle_law W.fn _ i (chart i) (hRead i)
  exact opening_mixture_from_marked_cells J hL hN chart
    (fun i => (hm i).1) hGeom hSep (fun i => (hm i).2)

end WP.V5.CuspOpening

end
