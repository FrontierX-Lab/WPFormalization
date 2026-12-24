import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOrbifoldAtlas
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! Actual bounded Fenchel–Nielsen neighborhoods have finite physical
orbifold mass, with the original finite stabilizer weight. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Metric
open scoped ENNReal

namespace WP.V5.Local.BorderedWP

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open WP.V5.Local.Statements

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  {D : ReferencePants R P g} {L : Fin n → ℝ} {F : ClassicalFNCoordinates D L}
  {M : GeometricMarkingGroup P} {C : InversePrecompositionAction P L M}
  {ν : Measure (Moduli P L)}

set_option maxHeartbeats 850000 in
-- Only the actual chart stabilizer can identify points inside the same physical chart.
/-- The quotient image of a genuine open subset of one actual chart has
mass at most the original marked Fenchel–Nielsen mass of the subset. -/
theorem orbifoldMeasureCharts_chart_image_le_marked
    (O : OrbifoldMeasureCharts P F M C ν) (i : ℕ)
    (S : Set (MarkedClass P L)) (hS : IsOpen S) (hSub : S ⊆ O.domain i) :
    ν (forgetMarking P L '' S) ≤ markedFNMeasure F S := by
  classical
  let q := forgetMarking P L
  let μ := markedFNMeasure F
  let U := O.domain i
  let H := actualStabilizer P L C (O.centre i)
  let : Finite H := O.stabilizer_finite i
  let : Fintype H := Fintype.ofFinite H
  let : MulAction (MappingClass P M) (MarkedClass P L) := C.action
  let : ContinuousConstSMul (MappingClass P M) (MarkedClass P L) := ⟨C.continuous⟩
  have hE : MeasurableSet (q '' S) := ((isOpenMap_forgetMarking C) _ hS).measurableSet
  have hPre : q ⁻¹' (q '' S) ∩ U ⊆ ⋃ a : H, move P L C a.val '' S := by
    rintro x ⟨⟨y,hy,he⟩,hx⟩
    obtain ⟨a,ha⟩ := (C.orbit_fibres y x).mp he
    have hA : a ∈ H := by
      by_contra hA
      exact Set.disjoint_left.mp (O.separated i a hA) (show x ∈ move P L C a '' U from
        ⟨y,hSub hy,ha⟩) hx
    exact mem_iUnion.mpr ⟨⟨a,hA⟩,y,hy,ha⟩
  have hTranslate (a : H) : μ (move P L C a.val '' S) = μ S := by
    have hPres := O.marked_invariant a.val
    have hM : MeasurableSet (move P L C a.val '' S) :=
      (isOpenMap_smul a.val _ hS).measurableSet
    have he : Function.Injective (move P L C a.val) :=
      (Homeomorph.smul a.val).injective
    calc
      _ = (μ.map (move P L C a.val)) (move P L C a.val '' S) := by rw [hPres.map_eq]
      _ = _ := by rw [Measure.map_apply hPres.measurable hM,preimage_image_eq _ he]
  let d := (Nat.card H : ℝ≥0∞)
  have hd : d ≠ 0 := by
    change (Nat.card H : ℝ≥0∞) ≠ 0
    exact_mod_cast (Nat.card_pos (α := H)).ne'
  have hd₀ : d ≠ ⊤ := ENNReal.natCast_ne_top _
  have hMeasure : ν (q '' S) = d⁻¹ * μ (q ⁻¹' (q '' S) ∩ U) := by
    have he := congrArg (fun m : Measure (Moduli P L) => m (q '' S)) (O.measure_eq i)
    change (ν.restrict (q '' U)) (q '' S) =
      (d⁻¹ • (μ.restrict U).map q) (q '' S) at he
    rwa [Measure.restrict_apply hE,inter_eq_left.mpr (image_mono hSub),Measure.smul_apply,
      Measure.map_apply (measurable_forgetMarking P L) hE,
      Measure.restrict_apply (hE.preimage (measurable_forgetMarking P L)),smul_eq_mul] at he
  change ν (q '' S) ≤ μ S
  calc
    _ = d⁻¹ * μ (q ⁻¹' (q '' S) ∩ U) := hMeasure
    _ ≤ d⁻¹ * ∑' a : H, μ (move P L C a.val '' S) :=
      mul_le_mul_of_nonneg_left ((measure_mono hPre).trans (measure_iUnion_le _)) zero_le
    _ = μ S := by
      rw [tsum_fintype]
      simp only [hTranslate,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [← Nat.card_eq_fintype_card,← show d = (Nat.card H : ℝ≥0∞) from rfl,
        ← mul_assoc,ENNReal.inv_mul_cancel hd hd₀,one_mul]

private theorem markedFNMeasure_preimage_coordinate_ball_finite (r : ℝ) :
    let f := fun x : MarkedClass P L => (F.chart x).val
    markedFNMeasure F (f ⁻¹' Metric.ball 0 r) < ⊤ := by
  intro f
  let B : Set (FNCoordinateSpace g n) := Metric.ball 0 r
  let p : PositiveFNDomain g n → FNCoordinateSpace g n := Subtype.val
  have hB : MeasurableSet B := isOpen_ball.measurableSet
  have hf : Measurable f := measurable_subtype_coe.comp F.chart.continuous.measurable
  rw [markedFNMeasure,
    Measure.map_apply F.chart.symm.continuous.measurable (hB.preimage hf)]
  have he : F.chart.symm ⁻¹' (f ⁻¹' B) = p ⁻¹' B := by
    ext x
    simp only [f,p,mem_preimage,F.chart.apply_symm_apply]
  rw [he,← Measure.map_apply measurable_subtype_coe hB,positiveCoordinateMeasure_map]
  exact (Measure.restrict_apply_le _ _).trans_lt
    (Metric.isBounded_ball.measure_lt_top (μ := volume))

/-- The genuine physical orbifold measure is σ-finite on every fixed
boundary slice. The countable bounded chart cover is in the original quotient. -/
theorem orbifoldMeasureCharts_sigmaFinite (O : OrbifoldMeasureCharts P F M C ν) :
    SigmaFinite ν := by
  let q := forgetMarking P L
  let f := fun x : MarkedClass P L => (F.chart x).val
  have hf : Continuous f := continuous_subtype_val.comp F.chart.continuous
  let S (j : ℕ × ℕ) := O.domain j.1 ∩ f ⁻¹' Metric.ball 0 (j.2 : ℝ)
  let T (j : ℕ × ℕ) := q '' S j
  refine Measure.sigmaFinite_of_countable (countable_range T) ?_ ?_
  · rintro _ ⟨j,rfl⟩
    have hO : IsOpen (S j) := (O.domain_open j.1).inter (isOpen_ball.preimage hf)
    exact (orbifoldMeasureCharts_chart_image_le_marked O j.1 (S j) hO inter_subset_left).trans_lt
      ((measure_mono inter_subset_right).trans_lt
        (markedFNMeasure_preimage_coordinate_ball_finite _))
  · apply eq_univ_of_forall
    intro y
    have hy : y ∈ ⋃ i, q '' O.domain i := O.cover.symm ▸ mem_univ y
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
    obtain ⟨j,hj⟩ := exists_nat_gt (dist (f x) 0)
    have hx' : x ∈ S (i,j) := ⟨hx,Metric.mem_ball.mpr hj⟩
    exact mem_sUnion.mpr ⟨T (i,j),mem_range_self _,x,hx',rfl⟩

/-- Every point of the actual physical quotient has a neighborhood of
finite original Weil–Petersson mass. -/
theorem orbifoldMeasureCharts_locallyFinite (O : OrbifoldMeasureCharts P F M C ν) :
    IsLocallyFiniteMeasure ν where
  finiteAtNhds := by
    intro y
    let q := forgetMarking P L
    let f := fun x : MarkedClass P L => (F.chart x).val
    have hf : Continuous f := continuous_subtype_val.comp F.chart.continuous
    have hy : y ∈ ⋃ i, q '' O.domain i := O.cover.symm ▸ mem_univ y
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
    let r := dist (f x) 0 + 1
    let S := O.domain i ∩ f ⁻¹' Metric.ball 0 r
    have hOpen : IsOpen S := (O.domain_open i).inter (isOpen_ball.preimage hf)
    have hxS : x ∈ S := ⟨hx,Metric.mem_ball.mpr (lt_add_one _)⟩
    exact ⟨q '' S,((isOpenMap_forgetMarking C) _ hOpen).mem_nhds ⟨x,hxS,rfl⟩,
      (orbifoldMeasureCharts_chart_image_le_marked O i S hOpen inter_subset_left).trans_lt
        ((measure_mono inter_subset_right).trans_lt
        (markedFNMeasure_preimage_coordinate_ball_finite _))⟩

/-- Countable actual orbifold atlases with the same original marked
symplectic measure give exactly the same measure on the physical quotient. -/
theorem orbifoldMeasureCharts_measure_eq
    {D' : ReferencePants R P g} {F' : ClassicalFNCoordinates D' L}
    {ν' : Measure (Moduli P L)} (O : OrbifoldMeasureCharts P F M C ν)
    (O' : OrbifoldMeasureCharts P F' M C ν') (hSame : markedFNMeasure F' = markedFNMeasure F) :
    ν = ν' := by
  let : MulAction (MappingClass P M) (MarkedClass P L) := C.action
  let : SecondCountableTopology (MarkedClass P L) := F.chart.isEmbedding.secondCountableTopology
  let H (i : ℕ) := actualStabilizer P L C (O.centre i)
  let H' (i : ℕ) := actualStabilizer P L C (O'.centre i)
  let : Finite (H 0) := O.stabilizer_finite 0
  let : Countable (MappingClass P M) := orbitChart_group_countable C.continuous (O.domain 0)
    (O.domain_open 0) ⟨O.centre 0,O.centre_mem 0⟩ (H 0) (O.invariant 0) (O.separated 0)
  refine orbitAtlas_measure_unique (markedFNMeasure F) (forgetMarking P L)
    (measurable_forgetMarking P L) C.orbit_fibres O.marked_invariant ν ν' O.domain O'.domain H H'
    O.stabilizer_finite O'.stabilizer_finite (fun i => (O.domain_open i).measurableSet)
    (fun i => (O'.domain_open i).measurableSet) O.image_measurable O'.image_measurable
    O.invariant O.separated O'.invariant O'.separated O.cover O'.cover O.measure_eq ?_
  intro i
  rw [← hSame]
  exact O'.measure_eq i

end WP.V5.Local.BorderedWP
