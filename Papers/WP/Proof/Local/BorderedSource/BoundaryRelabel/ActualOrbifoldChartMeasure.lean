import Papers.WP.Proof.Local.BorderedWP.AuxiliaryFamily
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OrbifoldAtlasOverlap

/-! Construction of the bordered quotient measure from actual finite-isotropy
neighbourhoods and the fixed marked Fenchel–Nielsen measure. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set

namespace WP.V5.Local.BorderedWP

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Statements
open WP.V5.BoundaryRelabelProposal

/-- The literal quotient by the reference mapping class action carries
the chartwise normalized Fenchel–Nielsen measure. -/
theorem exists_orbifoldMeasureCharts
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
    {D : ReferencePants R P g} {L : Fin n → ℝ}
    (F : ClassicalFNCoordinates D L) (M : WPSource.GeometricMarkingGroup P)
    (C : InversePrecompositionAction P L M)
    (centre : ℕ → MarkedClass P L) (U : ℕ → Set (MarkedClass P L))
    (hOpen : ∀ i, IsOpen (U i)) (hCentre : ∀ i, centre i ∈ U i)
    (hFinite : ∀ i, Finite (actualStabilizer P L C (centre i)))
    (hInv : ∀ i (a : actualStabilizer P L C (centre i)), move P L C a.val '' U i = U i)
    (hSep : ∀ i (a : WPSource.MappingClass P M), a ∉ actualStabilizer P L C (centre i) →
      Disjoint (move P L C a '' U i) (U i))
    (hImage : ∀ i, MeasurableSet (forgetMarking P L '' U i))
    (hCover : (⋃ i, forgetMarking P L '' U i) = univ)
    (hPres : ∀ a : WPSource.MappingClass P M,
      MeasurePreserving (move P L C a) (markedFNMeasure F) (markedFNMeasure F)) :
    ∃ ν : Measure (Moduli P L), Nonempty (OrbifoldMeasureCharts P F M C ν) := by
  let : MulAction (WPSource.MappingClass P M) (MarkedClass P L) := C.action
  let : SecondCountableTopology (MarkedClass P L) := F.chart.isEmbedding.secondCountableTopology
  let H (i : ℕ) := actualStabilizer P L C (centre i)
  let : Finite (H 0) := hFinite 0
  let : Countable (WPSource.MappingClass P M) :=
    orbitChart_group_countable C.continuous (U 0) (hOpen 0) ⟨centre 0, hCentre 0⟩
      (H 0) (hInv 0) (hSep 0)
  obtain ⟨ν, hν⟩ := exists_orbitAtlas_measure (markedFNMeasure F) (forgetMarking P L)
    (measurable_forgetMarking P L) C.orbit_fibres hPres U H
    hFinite (fun i => (hOpen i).measurableSet) hImage hInv hSep hCover
  exact ⟨ν, ⟨{
    centre := centre
    domain := U
    domain_open := hOpen
    centre_mem := hCentre
    stabilizer_finite := hFinite
    invariant := hInv
    separated := hSep
    image_measurable := hImage
    cover := hCover
    marked_invariant := hPres
    measure_eq := hν
  }⟩⟩

/-- A finite-mass marked representative set gives finite mass for the
actual bordered orbifold on the same Fenchel–Nielsen slice. -/
theorem orbifoldMeasureCharts_finite_of_representatives
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
    {D : ReferencePants R P g} {L : Fin n → ℝ}
    {F : ClassicalFNCoordinates D L} {M : WPSource.GeometricMarkingGroup P}
    {C : InversePrecompositionAction P L M} {ν : Measure (Moduli P L)}
    (O : OrbifoldMeasureCharts P F M C ν)
    (S : Set (MarkedClass P L)) (hS : MeasurableSet S)
    (hSurj : forgetMarking P L '' S = univ) (hMass : markedFNMeasure F S ≠ ⊤) :
    ν univ ≠ ⊤ := by
  let : MulAction (WPSource.MappingClass P M) (MarkedClass P L) := C.action
  let : SecondCountableTopology (MarkedClass P L) := F.chart.isEmbedding.secondCountableTopology
  let H (i : ℕ) := actualStabilizer P L C (O.centre i)
  let : Finite (H 0) := O.stabilizer_finite 0
  let : Countable (WPSource.MappingClass P M) :=
    orbitChart_group_countable C.continuous (O.domain 0) (O.domain_open 0)
      ⟨O.centre 0, O.centre_mem 0⟩ (H 0) (O.invariant 0) (O.separated 0)
  have hle := orbitAtlas_measure_univ_le (markedFNMeasure F) ν (forgetMarking P L)
    (measurable_forgetMarking P L) C.orbit_fibres O.marked_invariant O.domain H
    O.stabilizer_finite (fun i => (O.domain_open i).measurableSet) O.image_measurable
    O.invariant O.separated O.cover O.measure_eq S hS hSurj
  exact ne_top_of_le_ne_top hMass hle

/-- Bounded physical Fenchel–Nielsen coordinates for a set of marked
representatives suffice for finiteness of the actual quotient measure. -/
theorem orbifoldMeasureCharts_finite_of_bounded_representatives
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
    {D : ReferencePants R P g} {L : Fin n → ℝ}
    {F : ClassicalFNCoordinates D L} {M : WPSource.GeometricMarkingGroup P}
    {C : InversePrecompositionAction P L M} {ν : Measure (Moduli P L)}
    (O : OrbifoldMeasureCharts P F M C ν)
    (S : Set (MarkedClass P L)) (hS : MeasurableSet S)
    (hSurj : forgetMarking P L '' S = univ)
    (hBound : Bornology.IsBounded ((fun x => (F.chart x).val) '' S)) :
    ν univ ≠ ⊤ := by
  let f : MarkedClass P L → FNCoordinateSpace g n := Subtype.val ∘ F.chart
  have hf : MeasurableEmbedding f :=
    (MeasurableEmbedding.subtype_coe (fnPositiveCone_open g n).measurableSet).comp
      F.chart.toMeasurableEquiv.measurableEmbedding
  have hMap : (markedFNMeasure F).map f =
      (volume : Measure (FNCoordinateSpace g n)).restrict (fnPositiveCone g n) := by
    rw [markedFNMeasure, Measure.map_map hf.measurable F.chart.symm.continuous.measurable]
    have hComp : f ∘ F.chart.symm = Subtype.val := by
      funext x
      simp [f]
    rw [hComp, positiveCoordinateMeasure_map]
  have hMass : markedFNMeasure F S =
      ((volume : Measure (FNCoordinateSpace g n)).restrict (fnPositiveCone g n)) (f '' S) := by
    rw [← hMap, Measure.map_apply hf.measurable (hf.measurableSet_image.mpr hS),
      preimage_image_eq _ hf.injective]
  apply orbifoldMeasureCharts_finite_of_representatives O S hS hSurj
  rw [hMass]
  exact ((Measure.restrict_apply_le _ _).trans_lt
    (hBound.measure_lt_top (μ := volume))).ne

#print axioms orbifoldMeasureCharts_finite_of_bounded_representatives

#print axioms orbifoldMeasureCharts_finite_of_representatives

#print axioms exists_orbifoldMeasureCharts

end WP.V5.Local.BorderedWP
