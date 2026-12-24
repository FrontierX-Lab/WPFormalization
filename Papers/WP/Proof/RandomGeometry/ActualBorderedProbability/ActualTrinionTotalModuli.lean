import Papers.WP.Proof.Local.GenuineCutModuli.OriginalFiniteWPOrbifold
import Papers.WP.Proof.Local.ActualSupportFunctor.RegularityBorel
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.TotalPrimitiveLengthMeasure
import Mathlib.Probability.Kernel.Composition.MapComap

/-! The actual labelled trinion is a single unmarked class at each boundary
vector. Its varying-length quotient then has its intrinsic Borel section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedWP
open WP.V5.ActualCutFibres WP.V5.ActualSupportRegularity
open WP.V5.Local.WeilPetersson.Classical

variable {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val 3}
  (D : ReferencePants R P 0) (Z : Set (Fin 3))

/-- Read the actual ordered physical boundary lengths on the total unmarked quotient. -/
def actualTotalTrinionLength (P : PeripheralSystem R.val 3) (Z : Set (Fin 3)) :
    TotalModuli P Z → LengthFace 3 Z :=
  Quot.lift (fun ρ => ρ.val.1) (fun _ _ h => h.1)

private theorem continuous_actualTotalTrinionLength :
    Continuous (actualTotalTrinionLength P Z) := by
  apply continuous_quot_lift
  exact continuous_fst.comp continuous_subtype_val

include D in
private theorem actualTotalTrinionLength_bijective :
    Function.Bijective (actualTotalTrinionLength P Z) := by
  constructor
  · intro x y h
    obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
    obtain ⟨τ,rfl⟩ := Quot.exists_rep y
    change ρ.val.1 = τ.val.1 at h
    let L := ρ.val.1
    let a : BorderedWP.MarkedRepresentation P L.val := ⟨ρ.val.2,ρ.property⟩
    let b : BorderedWP.MarkedRepresentation P L.val :=
      ⟨τ.val.2,(congrArg Subtype.val h).symm ▸ τ.property⟩
    let _ : Subsingleton (BorderedWP.Moduli P L.val) := actual_moduli_pants_subsingleton D
    have hM : BorderedWP.toModuli a = BorderedWP.toModuli b := Subsingleton.elim _ _
    have hSlice := congrArg (moduliSlice P L) hM
    change Quot.mk _ ρ = Quot.mk _ (⟨(L,b.val),b.property⟩ : TotalRepresentation P Z) at hSlice
    have hb : (⟨(L,b.val),b.property⟩ : TotalRepresentation P Z) = τ :=
      Subtype.ext (Prod.ext h rfl)
    simpa only [hb] using hSlice
  · intro L
    obtain ⟨ρ⟩ := exists_actual_prescribed_marked_mixed_pants R P D L.val L.nonnegative
    exact ⟨moduliSlice P L (BorderedWP.toModuli ρ),rfl⟩

attribute [local instance] totalRepresentationMeasurable totalRepresentationBorel

/-- The actual varying-length trinion quotient is Borel isomorphic to its
physical labelled face, by the boundary-length readout itself. -/
def actualTotalTrinionLengthMeasurableEquiv : TotalModuli P Z ≃ᵐ LengthFace 3 Z := by
  let E := Equiv.ofBijective (actualTotalTrinionLength P Z) (actualTotalTrinionLength_bijective D Z)
  refine ⟨E,(continuous_actualTotalTrinionLength (P := P) Z).measurable,?_⟩
  let π (ρ : TotalRepresentation P Z) : LengthFace 3 Z := ρ.val.1
  have hCont : Continuous π := continuous_fst.comp continuous_subtype_val
  have hπ : Measurable π := hCont.measurable
  have hπSurj : Function.Surjective π := by
    intro L
    obtain ⟨ρ⟩ := exists_actual_prescribed_marked_mixed_pants R P D L.val L.nonnegative
    exact ⟨⟨(L,ρ.val),ρ.property⟩,rfl⟩
  let _ := raw_fricke_standard_borel P Z
  have hMap := hπ.map_measurableSpace_eq hπSurj
  change Measurable (E.symm : LengthFace 3 Z → TotalModuli P Z)
  rw [← hMap]
  change Measurable (fun ρ : TotalRepresentation P Z => E.symm (π ρ))
  have hLift : (fun ρ : TotalRepresentation P Z => E.symm (π ρ)) =
      fun ρ => (Quot.mk _ ρ : TotalModuli P Z) :=
    funext fun ρ => E.symm_apply_apply (Quot.mk _ ρ)
  rw [hLift]
  apply Continuous.measurable
  exact continuous_quot_mk

/-- A genuine fixed-length slice is the unique point chosen by the Borel section. -/
theorem moduliSlice_eq_actualTotalTrinionLengthMeasurableEquiv_symm
    (L : LengthFace 3 Z) (x : BorderedWP.Moduli P L.val) :
    moduliSlice P L x = (actualTotalTrinionLengthMeasurableEquiv D Z).symm L := by
  apply (actualTotalTrinionLengthMeasurableEquiv D Z).injective
  rw [MeasurableEquiv.apply_symm_apply]
  obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
  rfl

/-- The actual trinion varies measurably with its labelled physical lengths. -/
def actualTotalTrinionWPKernel : Kernel (LengthFace 3 Z) (TotalModuli P Z) :=
  Kernel.deterministic (actualTotalTrinionLengthMeasurableEquiv D Z).symm
    (actualTotalTrinionLengthMeasurableEquiv D Z).symm.measurable

/-- The joint trinion kernel is the fixed-slice actual normalized WP law
pushed into the same varying-length quotient. -/
theorem actualTotalTrinionWPKernel_eq_fixed_WP
    (L : LengthFace 3 Z) {F : BorderedWP.ClassicalFNCoordinates D L.val}
    {M : GeometricMarkingGroup P} {B : BorderedWP.InversePrecompositionAction P L.val M}
    {ν : Measure (BorderedWP.Moduli P L.val)}
    (O : BorderedWP.OrbifoldMeasureCharts P F M B ν) (hFin : ν univ ≠ ⊤) :
    actualTotalTrinionWPKernel D Z L = ((ν univ)⁻¹ • ν).map (moduliSlice P L) := by
  let μ := (ν univ)⁻¹ • ν
  let _ : IsProbabilityMeasure μ := orbifoldMeasureCharts_normalized_probability O hFin
  let x := (actualTotalTrinionLengthMeasurableEquiv D Z).symm L
  change Measure.dirac x = μ.map (moduliSlice P L)
  ext U hU
  rw [Measure.map_apply (measurable_moduliSlice P L) hU, Measure.dirac_apply' _ hU]
  by_cases h : x ∈ U
  · have hPre : moduliSlice P L ⁻¹' U = univ := eq_univ_of_forall fun y => by
      change moduliSlice P L y ∈ U
      rwa [moduliSlice_eq_actualTotalTrinionLengthMeasurableEquiv_symm D Z L y]
    simp [hPre,h]
  · have hPre : moduliSlice P L ⁻¹' U = ∅ := by
      ext y
      change moduliSlice P L y ∈ U ↔ False
      rw [moduliSlice_eq_actualTotalTrinionLengthMeasurableEquiv_symm D Z L y]
      exact iff_false_intro h
    simp [hPre,h]

/-- The joint law of the literal trinion's physical primitive length measure. -/
def actualTotalTrinionPrimitiveLengthKernel : Kernel (LengthFace 3 Z) (Measure ℝ) :=
  (actualTotalTrinionWPKernel D Z).map (totalActualPrimitiveLengthMeasure P Z)

/-- Each fibre gives the normalized primitive length law under the same
original physical WP measure at its actual boundary vector. -/
theorem actualTotalTrinionPrimitiveLengthKernel_eq_fixed_WP
    (L : LengthFace 3 Z) {F : BorderedWP.ClassicalFNCoordinates D L.val}
    {M : GeometricMarkingGroup P} {B : BorderedWP.InversePrecompositionAction P L.val M}
    {ν : Measure (BorderedWP.Moduli P L.val)}
    (O : BorderedWP.OrbifoldMeasureCharts P F M B ν) (hFin : ν univ ≠ ⊤) :
    actualTotalTrinionPrimitiveLengthKernel D Z L =
      ((ν univ)⁻¹ • ν).map (actualPrimitiveLengthMeasure P L.val) := by
  let f := totalActualPrimitiveLengthMeasure P Z
  have hf : Measurable f := measurable_totalActualPrimitiveLengthMeasure P Z
  change Kernel.map (actualTotalTrinionWPKernel D Z) f L = _
  rw [Kernel.map_apply _ hf, actualTotalTrinionWPKernel_eq_fixed_WP D Z L O hFin,
    Measure.map_map hf (measurable_moduliSlice P L)]
  congr 1
  funext x
  exact totalActualPrimitiveLengthMeasure_moduliSlice P Z L x

/-- Every boundary vector has an actual fixed WP atlas whose normalized
primitive length law is the corresponding probability kernel fibre. -/
theorem actualTotalTrinionPrimitiveLengthKernel_probability (L : LengthFace 3 Z) :
    IsProbabilityMeasure (actualTotalTrinionPrimitiveLengthKernel D Z L) := by
  obtain ⟨ρ⟩ := exists_actual_prescribed_marked_mixed_pants R P D L.val L.nonnegative
  let F := actualFixedMarkedPantsCoordinates D ρ
  let M := actualGeometricMarkingGroup P
  obtain ⟨ν,hFin,⟨O⟩⟩ := exists_actual_fixed_marked_pants_orbifold D M F L.nonnegative
  rw [actualTotalTrinionPrimitiveLengthKernel_eq_fixed_WP D Z L O hFin]
  exact actual_primitive_length_process_probability P L.val O hFin

end WP.V5.Local.BorderedSource
