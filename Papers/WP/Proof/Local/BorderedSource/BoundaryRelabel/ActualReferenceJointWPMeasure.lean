import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualJointOrbifoldChartRestriction
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualTotalFrickeOrbifoldMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualJointFNOriginRetarget
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Measurable reassembly of the original WP slice masses on their true
varying-length quotient, using their genuine finite-action charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.BoundaryRelabelProposal

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {D : ReferencePants R P g} {Z : Set (Fin n)}

/-- A finite-action chart may use the same finite subgroup throughout
the length face, even when it contains points with smaller stabilizers.
Its fibre restrictions have the actual original WP measure by overlap
uniqueness with the original finite-isotropy charts. -/
private theorem actual_reference_fixed_wp_chart_restrict
    (M : GeometricMarkingGroup P)
    (U : ℕ → Set (TotalMarkedClass P Z))
    (K : ℕ → Subgroup (MappingClass P M))
    (hU : ∀ i, IsOpen (U i)) (hK : ∀ i, Finite (K i))
    (hCover : (⋃ i, totalForgetMarking P Z '' U i) = univ)
    (L : LengthFace n Z) (F : BorderedWP.ClassicalFNCoordinates D L.val)
    (mu : Measure (BorderedWP.Moduli P L.val))
    (O : BorderedWP.OrbifoldMeasureCharts P F M
      (BorderedWP.actualBorderedInversePrecompositionAction P L.val M) mu)
    (hInv : ∀ i (a : K i),
      move P L.val (BorderedWP.actualBorderedInversePrecompositionAction P L.val M)
        a.val ''
        (markedSlice P L ⁻¹' U i) = markedSlice P L ⁻¹' U i)
    (hSep : ∀ i (a : MappingClass P M), a ∉ K i →
      Disjoint (move P L.val (BorderedWP.actualBorderedInversePrecompositionAction P L.val M)
          a ''
        (markedSlice P L ⁻¹' U i))
        (markedSlice P L ⁻¹' U i)) :
    let ν := mu
    let f := F
    let q := BorderedWP.forgetMarking P L.val
    ∀ i, ν.restrict (q '' (markedSlice P L ⁻¹' U i)) =
      ((Nat.card (K i) : ℝ≥0∞))⁻¹ •
        (((BorderedWP.markedFNMeasure f).restrict
          (markedSlice P L ⁻¹' U i)).map q) := by
  intro ν f q
  let C := BorderedWP.actualBorderedInversePrecompositionAction P L.val M
  let V (i : ℕ) := markedSlice P L ⁻¹' U i
  let : MulAction (MappingClass P M) (BorderedWP.MarkedClass P L.val) := C.action
  let : SecondCountableTopology (BorderedWP.MarkedClass P L.val) :=
    f.chart.isEmbedding.secondCountableTopology
  let : Finite (actualStabilizer P L.val C (O.centre 0)) := O.stabilizer_finite 0
  let : Countable (MappingClass P M) :=
    orbitChart_group_countable C.continuous (O.domain 0) (O.domain_open 0)
      ⟨O.centre 0, O.centre_mem 0⟩ _ (O.invariant 0) (O.separated 0)
  have hVM (i : ℕ) : MeasurableSet (V i) :=
    ((hU i).preimage (continuous_markedSlice P L)).measurableSet
  have hImage (i : ℕ) : MeasurableSet (q '' V i) := by
    rw [← preimage_totalForgetMarking_image_slice P Z L (U i)]
    exact (((isOpenMap_totalForgetMarking P Z) _ (hU i)).measurableSet).preimage
      (measurable_moduliSlice P L)
  have hCov : (⋃ i, q '' V i) = univ := by
    have hSlice (i : ℕ) : q '' V i = moduliSlice P L ⁻¹' (totalForgetMarking P Z '' U i) :=
      (preimage_totalForgetMarking_image_slice P Z L (U i)).symm
    simp_rw [hSlice]
    rw [← preimage_iUnion, show (⋃ i, totalForgetMarking P Z '' U i) = univ from hCover,
      preimage_univ]
  let m := BorderedWP.markedFNMeasure f
  have hq : Measurable q := BorderedWP.measurable_forgetMarking P L.val
  obtain ⟨ν', hν'⟩ := WP.V5.BoundaryRelabelProposal.exists_orbitAtlas_measure m q hq
    C.orbit_fibres O.marked_invariant
    V K hK hVM hImage hInv hSep hCov
  have hEq : ν = ν' := orbitAtlas_measure_unique m q hq C.orbit_fibres O.marked_invariant
    ν ν' O.domain V (fun i => actualStabilizer P L.val C (O.centre i)) K
    O.stabilizer_finite hK (fun i => (O.domain_open i).measurableSet) hVM
    O.image_measurable hImage O.invariant O.separated hInv hSep O.cover hCov O.measure_eq hν'
  rw [hEq]
  exact hν'

/-- A jointly measurable physical FN chart and a common countable open
finite-action atlas make the same original fixed WP measures jointly Borel.
The only fibre weights are the multiplicities proved by orbit overlap. -/
private theorem actual_reference_joint_wp_measure_of_finite_atlas
    (M : GeometricMarkingGroup P)
    (F : ∀ L : LengthFace n Z, BorderedWP.ClassicalFNCoordinates D L.val)
    (mu : ∀ L : LengthFace n Z, Measure (BorderedWP.Moduli P L.val))
    (O : ∀ L, BorderedWP.OrbifoldMeasureCharts P (F L) M
      (BorderedWP.actualBorderedInversePrecompositionAction P L.val M) (mu L))
    (chart : TotalMarkedClass P Z ≃ᵐ LengthFace n Z × PositiveFNDomain g n)
    (hChart : ∀ (L : LengthFace n Z) (x : BorderedWP.MarkedClass P L.val),
      chart (markedSlice P L x) =
        (L, (F L).chart x))
    (U : ℕ → Set (TotalMarkedClass P Z))
    (K : ℕ → Subgroup (MappingClass P M))
    (hU : ∀ i, IsOpen (U i)) (hK : ∀ i, Finite (K i))
    (hCover : (⋃ i, totalForgetMarking P Z '' U i) = univ)
    (hInv : ∀ (L : LengthFace n Z) i (a : K i),
      BorderedWP.move P L.val (BorderedWP.actualBorderedInversePrecompositionAction P L.val M)
        a.val ''
        (markedSlice P L ⁻¹' U i) = markedSlice P L ⁻¹' U i)
    (hSep : ∀ (L : LengthFace n Z) i (a : MappingClass P M),
      a ∉ K i → Disjoint
        (BorderedWP.move P L.val (BorderedWP.actualBorderedInversePrecompositionAction P L.val M)
          a ''
          (markedSlice P L ⁻¹' U i))
        (markedSlice P L ⁻¹' U i)) :
    Measurable (fun L : LengthFace n Z =>
      (mu L).map (moduliSlice P L)) := by
  let q := totalForgetMarking P Z
  have hq : Measurable q := (continuous_totalForgetMarking P Z).measurable
  let V (i : ℕ) := q '' U i
  let W := disjointed V
  have hV (i : ℕ) : MeasurableSet (V i) :=
    ((isOpenMap_totalForgetMarking P Z) _ (hU i)).measurableSet
  have hW (i : ℕ) : MeasurableSet (W i) := MeasurableSet.disjointed hV i
  have hWCov : (⋃ i, W i) = univ := iUnion_disjointed.trans hCover
  let N (L : LengthFace n Z) :=
    (mu L).map (moduliSlice P L)
  let m := positiveCoordinateMeasure g n
  let : SigmaFinite m := SigmaFinite.of_map _ continuous_subtype_val.measurable.aemeasurable (by
    rw [positiveCoordinateMeasure_map]
    infer_instance)
  change Measurable N
  apply Measure.measurable_of_measurable_coe
  intro T hT
  have hUnion : (⋃ i, T ∩ W i) = T := by rw [← inter_iUnion, hWCov, inter_univ]
  have hSum (L : LengthFace n Z) : N L T = ∑' i, N L (T ∩ W i) := by
    calc
      _ = N L (⋃ i, T ∩ W i) := congrArg (N L) hUnion.symm
      _ = _ := measure_iUnion
        ((disjoint_disjointed V).mono fun i j h => h.mono inter_subset_right inter_subset_right)
        (fun i => hT.inter (hW i))
  simp_rw [hSum]
  apply Measurable.tsum
  intro i
  let Tᵢ := T ∩ W i
  have hTᵢ : MeasurableSet Tᵢ := hT.inter (hW i)
  let E := chart.symm ⁻¹' (U i ∩ q ⁻¹' Tᵢ)
  have hE : MeasurableSet E := ((hU i).measurableSet.inter (hTᵢ.preimage hq)).preimage
    chart.symm.measurable
  have hPatch (L : LengthFace n Z) :
      N L Tᵢ = ((Nat.card (K i) : ℝ≥0∞))⁻¹ * m (Prod.mk L ⁻¹' E) := by
    let e := moduliSlice P L
    let q₀ := BorderedWP.forgetMarking P L.val
    let f := F L
    let ν := mu L
    let A₀ := e ⁻¹' Tᵢ
    let U₀ := markedSlice P L ⁻¹' U i
    have he : Measurable e := measurable_moduliSlice P L
    have hq₀ : Measurable q₀ := BorderedWP.measurable_forgetMarking P L.val
    have hA₀ : MeasurableSet A₀ := hTᵢ.preimage he
    have hU₀ : MeasurableSet U₀ := ((hU i).preimage (continuous_markedSlice P L)).measurableSet
    have hSub : A₀ ⊆ q₀ '' U₀ := by
      change e ⁻¹' Tᵢ ⊆ BorderedWP.forgetMarking P L.val '' (markedSlice P L ⁻¹' U i)
      rw [← preimage_totalForgetMarking_image_slice P Z L (U i)]
      exact preimage_mono (inter_subset_right.trans (disjointed_subset V i))
    have hLocal := congrArg (fun μ : Measure (BorderedWP.Moduli P L.val) => μ A₀)
      (actual_reference_fixed_wp_chart_restrict M U K hU hK hCover L (F L) (mu L)
        (O L) (hInv L) (hSep L) i)
    change (ν.restrict (q₀ '' U₀)) A₀ =
      (((Nat.card (K i) : ℝ≥0∞))⁻¹ • ((BorderedWP.markedFNMeasure f).restrict U₀).map q₀) A₀
      at hLocal
    rw [Measure.restrict_apply hA₀, inter_eq_left.mpr hSub, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hq₀ hA₀, Measure.restrict_apply (hA₀.preimage hq₀)] at hLocal
    change (ν.map e) Tᵢ = _
    rw [Measure.map_apply he hTᵢ, hLocal, BorderedWP.markedFNMeasure,
      Measure.map_apply f.chart.symm.continuous.measurable ((hA₀.preimage hq₀).inter hU₀)]
    have hCoord : f.chart.symm ⁻¹' (q₀ ⁻¹' A₀ ∩ U₀) = Prod.mk L ⁻¹' E := by
      ext z
      have hz : chart.symm (L, z) = markedSlice P L (f.chart.symm z) := by
        apply chart.injective
        rw [chart.apply_symm_apply, hChart, f.chart.apply_symm_apply]
      change (q₀ (f.chart.symm z) ∈ A₀ ∧ f.chart.symm z ∈ U₀) ↔
        (chart.symm (L, z) ∈ U i ∧ q (chart.symm (L, z)) ∈ Tᵢ)
      have hqSlice : q (markedSlice P L (f.chart.symm z)) = e (q₀ (f.chart.symm z)) :=
        totalForgetMarking_markedSlice P Z L (f.chart.symm z)
      rw [hz, hqSlice]
      exact and_comm
    rw [hCoord]
  change Measurable (fun L => N L Tᵢ)
  simp_rw [hPatch]
  exact (measurable_measure_prodMk_left hE).const_mul _

/-- Fixed original WP measures on the literal marked slices form a
measurable family on the original total unmarked space. -/
theorem actual_original_reference_joint_WP_measure_measurable
    (M : GeometricMarkingGroup P)
    (F : ∀ L : LengthFace n Z, BorderedWP.ClassicalFNCoordinates D L.val)
    (mu : ∀ L : LengthFace n Z, Measure (BorderedWP.Moduli P L.val))
    (O : ∀ L, BorderedWP.OrbifoldMeasureCharts P (F L) M
      (BorderedWP.actualBorderedInversePrecompositionAction P L.val M) (mu L))
    (chart : TotalMarkedClass P Z ≃ᵐ LengthFace n Z × PositiveFNDomain g n)
    (hChart : ∀ (L : LengthFace n Z) (x : BorderedWP.MarkedClass P L.val),
      chart (markedSlice P L x) =
        (L, (F L).chart x))
    : Measurable (fun L => (mu L).map (moduliSlice P L)) := by
  classical
  let Y := TotalMarkedClass P Z
  have hProper := actual_total_marking_properlyDiscontinuous P Z M
  let K := MappingClass P M
  let : MulAction K Y := actualTotalMarkedAction P Z M
  let : ContinuousConstSMul K Y := ⟨continuous_actualTotalMarkedMove P Z M⟩
  let : ProperlyDiscontinuousSMul K Y := hProper
  let : SecondCountableTopology Y := actual_totalMarkedFricke_secondCountableTopology P Z
  choose U hU hx hInv hSep using
    (fun x : Y => actual_total_marked_finite_isotropy_neighborhood P Z M hProper x)
  obtain ⟨T, hCount, hCov⟩ := TopologicalSpace.countable_cover_nhds
    (fun x => (hU x).mem_nhds (hx x))
  have hCoverPoint (x : Y) : ∃ y ∈ T, x ∈ U y := by
    have h : x ∈ ⋃ (y : Y) (_ : y ∈ T), U y := hCov.symm ▸ mem_univ x
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp h
    exact ⟨y, hy, hxy⟩
  let L₀ : LengthFace n Z := ⟨fun i => if i ∈ Z then 0 else 1, by
    intro i
    exact ⟨fun hi => by simp [hi], fun hi => by simp [hi]⟩⟩
  let x₀ := chart.symm (L₀, ⟨(fun _ => 1, 0), fun _ => zero_lt_one⟩)
  obtain ⟨y₀, hy₀, _⟩ := hCoverPoint x₀
  let : Nonempty T := ⟨⟨y₀, hy₀⟩⟩
  let : Countable T := hCount.to_subtype
  obtain ⟨j, hj⟩ := exists_surjective_nat T
  let c (i : ℕ) : Y := (j i).val
  let V (i : ℕ) := U (c i)
  let Q (i : ℕ) := MulAction.stabilizer K (c i)
  have hFinite (i : ℕ) : Finite (Q i) :=
    (ProperlyDiscontinuousSMul.finite_stabilizer (c i)).to_subtype
  have hImageCover : (⋃ i, totalForgetMarking P Z '' V i) = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨x, rfl⟩ := (surjective_totalForgetMarking P Z) z
    obtain ⟨y, hy, hxy⟩ := hCoverPoint x
    obtain ⟨i, hi⟩ := hj ⟨y, hy⟩
    have hc : c i = y := congrArg Subtype.val hi
    have hxi : x ∈ V i := by
      change x ∈ U (c i)
      rwa [hc]
    exact mem_iUnion.mpr ⟨i, x, hxi, rfl⟩
  refine actual_reference_joint_wp_measure_of_finite_atlas M F mu O chart hChart V Q
    (fun i => hU (c i)) hFinite hImageCover ?_ ?_
  · intro L i a
    let C := BorderedWP.actualBorderedInversePrecompositionAction P L.val M
    let : MulAction K (BorderedWP.MarkedClass P L.val) := C.action
    let V₀ := markedSlice P L ⁻¹' V i
    have hIn (b : Q i) (x : BorderedWP.MarkedClass P L.val) (hx : x ∈ V₀) :
        BorderedWP.move P L.val C b.val x ∈ V₀ := by
      change markedSlice P L (BorderedWP.move P L.val C b.val x) ∈ V i
      rw [← actualTotalMarkedMove_markedSlice P Z M L C b.val x]
      have hImage : actualTotalMarkedMove P Z M b.val (markedSlice P L x) ∈
          (b.val • ·) '' U (c i) := ⟨markedSlice P L x, hx, rfl⟩
      rw [hInv (c i) b] at hImage
      exact hImage
    refine subset_antisymm (fun _ ⟨x, hx, he⟩ => he ▸ hIn a x hx) ?_
    intro x hx
    exact ⟨BorderedWP.move P L.val C a⁻¹.val x, hIn a⁻¹ x hx, smul_inv_smul a.val x⟩
  · intro L i a ha
    let C := BorderedWP.actualBorderedInversePrecompositionAction P L.val M
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hy
    have ha' : a • c i ≠ c i := ha
    apply disjoint_left.mp (hSep (c i) a ha') _ hy
    exact ⟨markedSlice P L x, hx, actualTotalMarkedMove_markedSlice P Z M L C a x⟩

end WP.V5.Local.BorderedSource
