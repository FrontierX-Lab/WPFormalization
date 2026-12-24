import Papers.WP.Proof.Local.WeilPetersson.MarkedChartSection
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OrbifoldAtlasOverlap

/-! At a point with trivial actual marked stabilizer, the old orbifold
measure identifies with a single FN chart, even when its original
chart center had nontrivial isotropy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Function MeasureTheory Set
open scoped ENNReal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.BoundaryRelabelProposal

namespace WP.V5.Brownian.BC

variable {Ψ : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry Ψ}
  {H : WP.External.HyperbolicCurveGeometry G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}

set_option maxHeartbeats 1000000 in
-- Shrinking separates only the finitely many remaining moves of the source chart.
/-- A free marked point in any original orbifold chart admits an open
neighborhood with no nontrivial original marking translates. -/
theorem actual_wp_exists_free_neighborhood_in_orbifold_chart
    (W : ClassicalWPTypeSource B g n hs)
    (k : ℕ) (x : MarkedClass W.referencePeripheral) (hx : x ∈ W.charts.domain k)
    (hSt : actualStabilizer W.referencePeripheral W.markingAction x = ⊥) :
    ∃ V : Set (MarkedClass W.referencePeripheral),
      IsOpen V ∧ x ∈ V ∧ V ⊆ W.charts.domain k ∧
      ∀ a : MappingClass W.referencePeripheral W.markingGroup, a ≠ 1 →
        Disjoint (move W.referencePeripheral W.markingAction a '' V) V := by
  classical
  let P := W.referencePeripheral
  let C := W.markingAction
  let K := MappingClass P W.markingGroup
  let L := actualStabilizer P C (W.charts.centre k)
  let : Finite L := W.charts.stabilizer_finite k
  let J := {a : L // a.val ≠ 1}
  let act (a : K) := move P C a
  let : T2Space (MarkedClass P) := W.fn.chart.isEmbedding.t2Space
  have hSeparate (a : J) : ∃ U : Set (MarkedClass P), IsOpen U ∧ x ∈ U ∧
      Disjoint (act a.val.val '' U) U := by
    have hNe : x ≠ act a.val.val x := by
      intro h
      apply a.property
      apply Subgroup.mem_bot.mp
      rw [←hSt]
      exact h.symm
    obtain ⟨S,T,hS,hT,hxS,hxT,hST⟩ := t2_separation hNe
    let U := S ∩ act a.val.val ⁻¹' T
    refine ⟨U,hS.inter (hT.preimage (C.continuous _)),⟨hxS,hxT⟩,?_⟩
    apply disjoint_left.mpr
    rintro z ⟨w,hw,rfl⟩ hz
    exact disjoint_left.mp hST hz.1 hw.2
  choose U hU hxU hDisj using hSeparate
  let V := W.charts.domain k ∩ ⋂ a : J, U a
  have hVU (a : J) : V ⊆ U a := fun _ hz => mem_iInter.mp hz.2 a
  refine ⟨V,(W.charts.domain_open k).inter (isOpen_iInter_of_finite hU),⟨hx,mem_iInter.mpr hxU⟩,
    inter_subset_left,fun a ha => ?_⟩
  by_cases hL : a ∈ L
  · let b : J := ⟨⟨a,hL⟩,ha⟩
    exact (hDisj b).mono (image_mono (hVU b)) (hVU b)
  · exact (W.charts.separated k a hL).mono (image_mono inter_subset_left) inter_subset_left

set_option maxHeartbeats 1000000 in
-- The full original isotropy denominator cancels against the sheet count.
/-- Any such free subchart inside the original atlas has exactly its
marked FN measure, and its quotient map is injective. -/
theorem actual_wp_measure_on_free_neighborhood_in_orbifold_chart
    (W : ClassicalWPTypeSource B g n hs)
    (k : ℕ) (V : Set (MarkedClass W.referencePeripheral)) (hV : IsOpen V)
    (hVD : V ⊆ W.charts.domain k)
    (hVSep : ∀ a : MappingClass W.referencePeripheral W.markingGroup, a ≠ 1 →
      Disjoint (move W.referencePeripheral W.markingAction a '' V) V) :
    MeasurableSet (W.q '' V) ∧ InjOn W.q V ∧
      (G.wpMeasure g n (fun _ => 0)).restrict (W.q '' V) =
        ((markedFNMeasure W.fn).restrict V).map W.q := by
  classical
  let P := W.referencePeripheral
  let C := W.markingAction
  let K := MappingClass P W.markingGroup
  let X := MarkedClass P
  let Q := G.Moduli g n (fun _ => 0)
  let q : X → Q := W.q
  let D := W.charts.domain k
  let U := q '' V
  let m := markedFNMeasure W.fn
  let μ := G.wpMeasure g n (fun _ => 0)
  let L := actualStabilizer P C (W.charts.centre k)
  let : MulAction K X := C.action
  let : SecondCountableTopology X := W.fn.chart.isEmbedding.secondCountableTopology
  let : Finite (actualStabilizer P C (W.charts.centre 0)) := W.charts.stabilizer_finite 0
  let : Finite L := W.charts.stabilizer_finite k
  let : Countable K :=
    orbitChart_group_countable C.continuous (W.charts.domain 0) (W.charts.domain_open 0)
      ⟨W.charts.centre 0,W.charts.centre_mem 0⟩ _ (W.charts.invariant 0) (W.charts.separated 0)
  let I : Subgroup K := ⊥
  let : Finite I := inferInstance
  have hFib (x y : X) : q x = q y ↔ ∃ a : K, a • x = y :=
    ⟨fun h => (C.orbit_fibres x y).mp (W.moduli.injective h),fun h =>
      congrArg W.moduli ((C.orbit_fibres x y).mpr h)⟩
  have hInj : InjOn q V := by
    intro x hx y hy he
    obtain ⟨a,ha⟩ := (hFib x y).mp he
    by_cases ho : a = 1
    · simpa only [ho,one_smul] using ha
    · exact False.elim (disjoint_left.mp (hVSep a ho) ⟨x,hx,ha⟩ hy)
  have hM : MeasurableSet U := by
    let : PolishSpace (PositiveFNDomain g n) := (fnPositiveCone_open g n).polishSpace
    let : PolishSpace X := W.fn.chart.isClosedEmbedding.polishSpace
    let : MeasurableSpace.CountablySeparated (UnmarkedClass P) :=
      countablySeparated_unmarked_of_charts P C W.fn W.moduli W.charts
    change MeasurableSet ((W.moduli ∘ forgetMarking P) '' V)
    rw [image_comp]
    refine W.moduli.measurableEmbedding.measurableSet_image.mpr
      (hV.measurableSet.image_of_measurable_injOn (measurable_forgetMarking P) ?_)
    intro x hx y hy he
    exact hInj hx hy (congrArg W.moduli he)
  refine ⟨hM,hInj,?_⟩
  have hDU : U ⊆ q '' D := image_mono hVD
  ext S hS
  have hSm : MeasurableSet (S ∩ U) := hS.inter hM
  have hSub : S ∩ U ⊆ (q '' D) ∩ (q '' V) := fun _ hy => ⟨hDU hy.2,hy.2⟩
  have hIInv (a : I) : (fun x : X => a.val • x) '' V = V := by
    have ha : a.val = 1 := Subgroup.mem_bot.mp a.property
    simp [ha]
  have hISep (a : K) (ha : a ∉ I) : Disjoint ((fun x : X => a • x) '' V) V :=
    hVSep a (fun h => ha (Subgroup.mem_bot.mpr h))
  have ho := orbitChart_overlapMass m q W.q_measurable hFib W.charts.marked_invariant
    D V (W.charts.domain_open k).measurableSet hV.measurableSet L I
    (W.charts.invariant k) (W.charts.separated k) hIInv hISep (S ∩ U) hSm hSub
  have hIC : Nat.card I = 1 := Nat.card_unique
  rw [hIC,Nat.cast_one,one_mul] at ho
  have hN₀ : (Nat.card L : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  have hNf : (Nat.card L : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hRight : V ∩ q ⁻¹' (S ∩ U) = V ∩ q ⁻¹' S := by
    ext x
    exact ⟨fun hx => ⟨hx.1,hx.2.1⟩,fun hx => ⟨hx.1,hx.2,⟨x,hx.1,rfl⟩⟩⟩
  change (μ.restrict U) S = ((m.restrict V).map q) S
  rw [Measure.restrict_apply hS,Measure.map_apply W.q_measurable hS,
    Measure.restrict_apply (W.q_measurable hS)]
  have hLoc := congrArg (fun ν : Measure Q => ν (S ∩ U)) (W.charts.measure_eq k)
  change (μ.restrict (q '' D)) (S ∩ U) =
    ((Nat.card L : ℝ≥0∞)⁻¹ • ((m.restrict D).map q)) (S ∩ U) at hLoc
  rw [Measure.restrict_apply hSm,Measure.smul_apply,Measure.map_apply W.q_measurable hSm,
    Measure.restrict_apply (W.q_measurable hSm),
    inter_eq_left.mpr (fun _ h => hDU h.2),smul_eq_mul,inter_comm _ D,ho,hRight,
    ←mul_assoc,ENNReal.inv_mul_cancel hN₀ hNf,one_mul,inter_comm V] at hLoc
  exact hLoc

set_option maxHeartbeats 1000000 in
-- Transport from the covered orbit representative preserves the same marked FN measure.
/-- Every original marked point with trivial stabilizer has an open
neighborhood on which the quotient identifies the exact original WP
and marked FN measures, without changing which representative is used. -/
theorem actual_wp_exists_measured_free_neighborhood
    (W : ClassicalWPTypeSource B g n hs) (x : MarkedClass W.referencePeripheral)
    (hSt : actualStabilizer W.referencePeripheral W.markingAction x = ⊥) :
    ∃ V : Set (MarkedClass W.referencePeripheral),
      IsOpen V ∧ x ∈ V ∧ MeasurableSet (W.q '' V) ∧ InjOn W.q V ∧
      (G.wpMeasure g n (fun _ => 0)).restrict (W.q '' V) =
        ((markedFNMeasure W.fn).restrict V).map W.q := by
  let P := W.referencePeripheral
  let C := W.markingAction
  let K := MappingClass P W.markingGroup
  let X := MarkedClass P
  let : MulAction K X := C.action
  let q := W.q
  let m := markedFNMeasure W.fn
  have hCov : q x ∈ ⋃ k, q '' W.charts.domain k := by
    change q x ∈ ⋃ k, quotientToModuli P W.moduli '' W.charts.domain k
    rw [W.charts.cover]
    trivial
  obtain ⟨k,y,hy,hqEq⟩ := mem_iUnion.mp hCov
  obtain ⟨a,ha⟩ := (C.orbit_fibres y x).mp (W.moduli.injective hqEq)
  change a • y = x at ha
  have hY : actualStabilizer P C y = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro b hb
    have hFix : (a * b * a⁻¹) • x = x := by
      rw [←ha,mul_smul,inv_smul_smul,mul_smul]
      change a • (b • y) = a • y
      rw [show b • y = y from hb]
    have hMem : a * b * a⁻¹ ∈ (⊥ : Subgroup K) := hSt ▸ hFix
    apply Subgroup.mem_bot.mpr
    have he := Subgroup.mem_bot.mp hMem
    exact (MulAut.conj a).injective (he.trans (map_one (MulAut.conj a)).symm)
  obtain ⟨V,hV,hyV,hSub,hSep⟩ :=
    actual_wp_exists_free_neighborhood_in_orbifold_chart W k y hy hY
  obtain ⟨hM,hInj,hMass⟩ := actual_wp_measure_on_free_neighborhood_in_orbifold_chart W k V hV
    hSub hSep
  let T (z : X) := a⁻¹ • z
  let U := T ⁻¹' V
  have hT : Continuous T := C.continuous a⁻¹
  have hTx : T x = y := by
    change a⁻¹ • x = y
    rw [←ha,inv_smul_smul]
  have hqT (z : X) : q (T z) = q z :=
    congrArg W.moduli (((C.orbit_fibres z (T z)).mpr ⟨a⁻¹,rfl⟩).symm)
  have hImage : q '' U = q '' V := by
    ext v
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨T z,hz,hqT z⟩
    · rintro ⟨z,hz,rfl⟩
      have hTz : T (a • z) = z := inv_smul_smul a z
      refine ⟨a • z,?_,?_⟩
      · change T (a • z) ∈ V
        rwa [hTz]
      · rw [←hqT (a • z),hTz]
  refine ⟨U,hV.preimage hT,?_,hImage.symm ▸ hM,?_,?_⟩
  · change T x ∈ V
    rwa [hTx]
  · intro u hu v hv he
    have hz := hInj hu hv ((hqT u).trans (he.trans (hqT v).symm))
    simpa only [T,smul_inv_smul] using congrArg (fun z : X => a • z) hz
  have hPres : MeasurePreserving T m m := W.charts.marked_invariant a⁻¹
  have hMap : (m.restrict U).map T = m.restrict V := by
    rw [←Measure.restrict_map hT.measurable hV.measurableSet,hPres.map_eq]
  change (G.wpMeasure g n (fun _ => 0)).restrict (q '' U) = (m.restrict U).map q
  rw [hImage,hMass,←hMap,Measure.map_map W.q_measurable hT.measurable]
  exact congrArg (fun f => (m.restrict U).map f) (funext hqT)

end WP.V5.Brownian.BC
