import Papers.WP.Proof.Local.BorderedWP.Coordinates
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A physical symplectic coordinate transition preserves the original
marked Fenchel–Nielsen Lebesgue measure. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Set Filter MeasureTheory Module
open scoped ENNReal Topology UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Statements

def coordinateMapExtend {g n : ℕ}
    (f : PositiveFNDomain g n → PositiveFNDomain g n) (x : FNCoordinateSpace g n) :
    FNCoordinateSpace g n := by
  classical
  exact if hx : x ∈ fnPositiveCone g n then (f ⟨x,hx⟩).val else x

def coordinateExtend {g n : ℕ}
    (f : PositiveFNDomain g n ≃ₜ PositiveFNDomain g n) (x : FNCoordinateSpace g n) :
    FNCoordinateSpace g n := by
  classical
  exact if hx : x ∈ fnPositiveCone g n then (f ⟨x,hx⟩).val else x

private theorem coordinateExtend_at {g n : ℕ}
    (f : PositiveFNDomain g n ≃ₜ PositiveFNDomain g n) (x : PositiveFNDomain g n) :
    coordinateExtend f x.val = (f x).val := by simp [coordinateExtend,x.property]

private theorem coordinateExtend_injOn {g n : ℕ}
    (f : PositiveFNDomain g n ≃ₜ PositiveFNDomain g n) :
    InjOn (coordinateExtend f) (fnPositiveCone g n) := by
  intro x hx y hy he
  have h : (f ⟨x,hx⟩).val = (f ⟨y,hy⟩).val := by
    rw [← coordinateExtend_at f ⟨x,hx⟩,← coordinateExtend_at f ⟨y,hy⟩]
    exact he
  exact congrArg Subtype.val (f.injective (Subtype.ext h))

private theorem coordinateExtend_image {g n : ℕ}
    (f : PositiveFNDomain g n ≃ₜ PositiveFNDomain g n) :
    coordinateExtend f '' fnPositiveCone g n = fnPositiveCone g n := by
  apply subset_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [show coordinateExtend f x = (f ⟨x,hx⟩).val from coordinateExtend_at _ ⟨x,hx⟩]
    exact (f ⟨x,hx⟩).property
  · intro y hy
    obtain ⟨x,hx⟩ := f.surjective ⟨y,hy⟩
    exact ⟨x.val,x.property,(coordinateExtend_at f x).trans (congrArg Subtype.val hx)⟩

def fnCoordinateBasis (g n : ℕ) :
    Basis (Fin (pantsDimension g n) ⊕ Fin (pantsDimension g n)) ℝ (FNCoordinateSpace g n) :=
  (Pi.basisFun ℝ _).prod (Pi.basisFun ℝ _)

theorem positiveCoordinateMeasure_preserved_of_symplectic {g n : ℕ}
    (f : PositiveFNDomain g n ≃ₜ PositiveFNDomain g n)
    (D : FNCoordinateSpace g n → FNCoordinateSpace g n →L[ℝ] FNCoordinateSpace g n)
    (hD : ∀ x ∈ fnPositiveCone g n,
      HasFDerivWithinAt (coordinateExtend f) (D x) (fnPositiveCone g n) x)
    (hSymplectic : ∀ x ∈ fnPositiveCone g n,
      LinearMap.toMatrix (fnCoordinateBasis g n) (fnCoordinateBasis g n) (D x).toLinearMap ∈
        Matrix.symplecticGroup (Fin (pantsDimension g n)) ℝ) :
    MeasurePreserving f (positiveCoordinateMeasure g n) (positiveCoordinateMeasure g n) := by
  let U := fnPositiveCone g n
  let ν := (volume : Measure (FNCoordinateSpace g n)).restrict U
  let μ := positiveCoordinateMeasure g n
  have hU : MeasurableSet U := (fnPositiveCone_open g n).measurableSet
  let : Measure.IsAddHaarMeasure (volume : Measure (Fin (pantsDimension g n) → ℝ)) :=
    isAddHaarMeasure_volume_pi _
  let : Measure.IsAddHaarMeasure (volume : Measure (FNCoordinateSpace g n)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hDet (x : FNCoordinateSpace g n) (hx : x ∈ U) : (D x).det = 1 := by
    have h := SymplecticGroup.det_eq_one (hSymplectic x hx)
    rwa [LinearMap.det_toMatrix] at h
  have hDensity : ν.withDensity (fun x => ENNReal.ofReal |(D x).det|) = ν := by
    have hEq : (fun x => ENNReal.ofReal |(D x).det|) =ᵐ[ν] (1 : FNCoordinateSpace g n → ℝ≥0∞) := by
      filter_upwards [ae_restrict_mem hU] with x hx
      simp [hDet x hx]
    rw [withDensity_congr_ae hEq,withDensity_one]
  have hMap : Measure.map (coordinateExtend f) ν = ν := by
    have h := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure (FNCoordinateSpace g n))
      hU.nullMeasurableSet hD (coordinateExtend_injOn f)
    rw [show (volume : Measure (FNCoordinateSpace g n)).restrict U = ν from rfl,
      hDensity,coordinateExtend_image f] at h
    exact h
  have hMapSubtype : Measure.map (Subtype.val : PositiveFNDomain g n → FNCoordinateSpace g n) μ = ν :=
    positiveCoordinateMeasure_map g n
  have hC : ContinuousOn (coordinateExtend f) U := fun x hx => (hD x hx).continuousWithinAt
  have hF : AEMeasurable (coordinateExtend f) ν := hC.aemeasurable hU
  have hEmbed := MeasurableEmbedding.subtype_coe hU
  refine ⟨f.continuous.measurable, ?_⟩
  apply hEmbed.map_injective
  rw [Measure.map_map hEmbed.measurable f.continuous.measurable,hMapSubtype]
  have he : (Subtype.val : PositiveFNDomain g n → FNCoordinateSpace g n) ∘ f =
      coordinateExtend f ∘ Subtype.val := funext fun x => (coordinateExtend_at f x).symm
  rw [he,← AEMeasurable.map_map_of_aemeasurable
    (show AEMeasurable (coordinateExtend f) (Measure.map Subtype.val μ) by rwa [hMapSubtype])
    hEmbed.measurable.aemeasurable,hMapSubtype,hMap]

theorem bordered_markedFNMeasure_preserved_of_coordinateMeasure_preserving
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D₀ D₁ : ReferencePants R P g} {L₀ L₁ : Fin n → ℝ}
    (C₀ : BorderedWP.ClassicalFNCoordinates D₀ L₀)
    (C₁ : BorderedWP.ClassicalFNCoordinates D₁ L₁)
    (T : BorderedWP.MarkedClass P L₀ ≃ₜ BorderedWP.MarkedClass P L₁)
    (ht : MeasurePreserving ((C₀.chart.symm.trans T).trans C₁.chart)
      (positiveCoordinateMeasure g n) (positiveCoordinateMeasure g n)) :
    MeasurePreserving T (BorderedWP.markedFNMeasure C₀) (BorderedWP.markedFNMeasure C₁) := by
  let t := (C₀.chart.symm.trans T).trans C₁.chart
  have hComp :
      (C₁.chart.symm : PositiveFNDomain g n → BorderedWP.MarkedClass P L₁) ∘ t =
        T ∘ C₀.chart.symm := by
    funext x
    simp [t]
  refine ⟨T.continuous.measurable,?_⟩
  rw [BorderedWP.markedFNMeasure,BorderedWP.markedFNMeasure,
    Measure.map_map T.continuous.measurable C₀.chart.symm.continuous.measurable,← hComp,
    ← Measure.map_map C₁.chart.symm.continuous.measurable ht.measurable,ht.map_eq]

/-- A symplectic coordinate transition transports the marked measures
defined by the two actual bordered Fenchel–Nielsen charts. -/
theorem bordered_markedFNMeasure_preserved_of_symplectic
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D₀ D₁ : ReferencePants R P g} {L₀ L₁ : Fin n → ℝ}
    (C₀ : BorderedWP.ClassicalFNCoordinates D₀ L₀)
    (C₁ : BorderedWP.ClassicalFNCoordinates D₁ L₁)
    (T : BorderedWP.MarkedClass P L₀ ≃ₜ BorderedWP.MarkedClass P L₁)
    (d : FNCoordinateSpace g n → FNCoordinateSpace g n →L[ℝ] FNCoordinateSpace g n)
    (hd : ∀ x ∈ fnPositiveCone g n,
      HasFDerivWithinAt (coordinateExtend ((C₀.chart.symm.trans T).trans C₁.chart))
        (d x) (fnPositiveCone g n) x)
    (hs : ∀ x ∈ fnPositiveCone g n,
      LinearMap.toMatrix (fnCoordinateBasis g n) (fnCoordinateBasis g n) (d x).toLinearMap ∈
        Matrix.symplecticGroup (Fin (pantsDimension g n)) ℝ) :
    MeasurePreserving T (BorderedWP.markedFNMeasure C₀) (BorderedWP.markedFNMeasure C₁) :=
  bordered_markedFNMeasure_preserved_of_coordinateMeasure_preserving C₀ C₁ T
    (positiveCoordinateMeasure_preserved_of_symplectic _ d hd hs)

#print axioms positiveCoordinateMeasure_preserved_of_symplectic
#print axioms bordered_markedFNMeasure_preserved_of_symplectic

end WP.V5.BoundaryRelabelProposal
