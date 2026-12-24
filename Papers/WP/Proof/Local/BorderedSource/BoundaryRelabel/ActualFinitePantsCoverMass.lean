import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualBorderedBoundedTwistRepresentatives

/-! A finite family of physical pants decompositions with a length bound
suffices for finite original WP mass. Each orbit can use any of the reference
pants types in the cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Local.BorderedWP

open Set MeasureTheory
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.Statements WP.V5.Local.WPSource WP.V5.BoundaryRelabelProposal

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  {D : ReferencePants R P g} {L : Fin n → ℝ}

private def physicalCoordinateBox (g n : ℕ) (bound : ℝ) : Set (FNCoordinateSpace g n) :=
  Icc (0,0) (fun _ => bound, fun _ => bound)

private theorem measurable_markedFNMeasure_physicalCoordinateBox_lt_top
    (F : MeasurablePhysicalFNCoordinates D L) (bound : ℝ) :
    F.measure ((fun x => (F.chart x).val) ⁻¹' physicalCoordinateBox g n bound) < ⊤ := by
  let K := physicalCoordinateBox g n bound
  let f : PositiveFNDomain g n → FNCoordinateSpace g n := Subtype.val
  have hK : MeasurableSet K := measurableSet_Icc
  have hf : Measurable f := measurable_subtype_coe
  have hMeas := hK.preimage (hf.comp F.chart.measurable)
  change ((positiveCoordinateMeasure g n).map F.chart.symm) ((f ∘ F.chart) ⁻¹' K) < ⊤
  rw [Measure.map_apply F.chart.symm.measurable hMeas]
  have hSet : F.chart.symm ⁻¹' ((fun x => (F.chart x).val) ⁻¹' K) = f ⁻¹' K := by
    ext p
    simp only [mem_preimage, F.chart.apply_symm_apply, f]
  change positiveCoordinateMeasure g n
    (F.chart.symm ⁻¹' ((fun x => (F.chart x).val) ⁻¹' K)) < ⊤
  rw [hSet, ← Measure.map_apply hf hK, positiveCoordinateMeasure_map]
  exact (Measure.restrict_apply_le _ _).trans_lt
    (show IsCompact K from isCompact_Icc).measure_lt_top

/-- Finitely many reference pants charts with the same marked WP measure
suffice for finite quotient mass when every orbit has a length-bounded
representative in one of them. -/
theorem actual_bordered_orbifold_measure_finite_of_measurable_pants_cover
    (F : ClassicalFNCoordinates D L) {M : GeometricMarkingGroup P}
    {B : InversePrecompositionAction P L M} {ν : Measure (Moduli P L)}
    (O : OrbifoldMeasureCharts P F M B ν) {J : Type*} [Finite J]
    (D' : J → ReferencePants R P g)
    (F₀ : ∀ j, MeasurablePhysicalFNCoordinates (D' j) (fun _ => 0))
    (F' : ∀ j, MeasurablePhysicalFNCoordinates (D' j) L)
    (Z : ZeroSliceIdentification P) (B₀ : InversePrecompositionAction P (fun _ => 0) M)
    (bound : J → ℝ)
    (hSameMeasure : ∀ j, (F' j).measure = markedFNMeasure F)
    (hCover : ∀ p : Moduli P L, ∃ (j : J) (x : MarkedClass P L),
      forgetMarking P L x = p ∧ ∀ i, ((F' j).chart x).val.1 i ≤ bound j) :
    ν univ ≠ ⊤ := by
  classical
  let : Fintype J := Fintype.ofFinite J
  let S (j : J) := (fun x => ((F' j).chart x).val) ⁻¹' physicalCoordinateBox g n (bound j)
  have hMeas (j : J) : MeasurableSet (S j) := measurableSet_Icc.preimage
    (measurable_subtype_coe.comp (F' j).chart.measurable)
  have hFinite (j : J) : markedFNMeasure F (S j) < ⊤ := by
    rw [← hSameMeasure j]
    exact measurable_markedFNMeasure_physicalCoordinateBox_lt_top (F' j) (bound j)
  have hMass : markedFNMeasure F (⋃ j, S j) ≠ ⊤ := by
    apply ne_of_lt ((measure_iUnion_le S).trans_lt ?_)
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr (fun j _ => hFinite j)
  apply orbifoldMeasureCharts_finite_of_representatives O (⋃ j, S j)
    (MeasurableSet.iUnion hMeas) _ hMass
  apply eq_univ_of_forall
  intro p
  obtain ⟨j,x,hx,hℓ⟩ := hCover p
  obtain ⟨y,hy,hlen,ht⟩ :=
    exists_actual_bordered_measurable_representative_with_bounded_twists (F₀ j) Z M B₀ (F' j) B x
  refine ⟨y,mem_iUnion.mpr ⟨j,?_⟩,hy.trans hx⟩
  change ((0,0) : FNCoordinateSpace g n) ≤ ((F' j).chart y).val ∧
    ((F' j).chart y).val ≤ (fun _ => bound j, fun _ => bound j)
  refine ⟨⟨fun i => ((F' j).chart y).property i |>.le,fun i => (ht i).1⟩,
    ⟨fun i => (congrFun hlen i).trans_le (hℓ i),fun i => (ht i).2.le.trans (hℓ i)⟩⟩

/-- Finitely many reference pants charts with the same marked WP measure
suffice for finite quotient mass when every orbit has a length-bounded
representative in one of them. -/
theorem actual_bordered_orbifold_measure_finite_of_pants_cover
    (F : ClassicalFNCoordinates D L) {M : GeometricMarkingGroup P}
    {B : InversePrecompositionAction P L M} {ν : Measure (Moduli P L)}
    (O : OrbifoldMeasureCharts P F M B ν) {J : Type*} [Finite J]
    (D' : J → ReferencePants R P g)
    (F₀ : ∀ j, ClassicalFNCoordinates (D' j) (fun _ => 0))
    (F' : ∀ j, ClassicalFNCoordinates (D' j) L)
    (Z : ZeroSliceIdentification P) (B₀ : InversePrecompositionAction P (fun _ => 0) M)
    (bound : J → ℝ)
    (hSameMeasure : ∀ j, markedFNMeasure (F' j) = markedFNMeasure F)
    (hCover : ∀ p : Moduli P L, ∃ (j : J) (x : MarkedClass P L),
      forgetMarking P L x = p ∧ ∀ i, ((F' j).chart x).val.1 i ≤ bound j) :
    ν univ ≠ ⊤ :=
  actual_bordered_orbifold_measure_finite_of_measurable_pants_cover F O D'
    (fun j => MeasurablePhysicalFNCoordinates.ofClassical (F₀ j))
    (fun j => MeasurablePhysicalFNCoordinates.ofClassical (F' j)) Z B₀ bound hSameMeasure hCover

end WP.V5.Local.BorderedWP
