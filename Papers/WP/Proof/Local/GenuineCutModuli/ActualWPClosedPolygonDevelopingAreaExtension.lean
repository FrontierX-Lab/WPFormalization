import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPClosedOrbitDevelopingBaselineArea
import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPClosedPolygonRadialContinuity

/-! The glued developing area extends to the same marked closed surface
with zero mass at the marked center, and recovers its true area at zero defect. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open Set MeasureTheory WP.Geometry.HyperbolicModel WP.Topology.CanonicalOrientableEuler
open LeanEval.Topology.ClassificationOfSurfaces
open scoped MatrixGroups UpperHalfPlane

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (p : ℕ) (F : Model p 0 ≃ₜ OrbitSurface Γ)
variable [MeasurableSpace (ActualClosedPuncturedPolygon p)]
variable [BorelSpace (ActualClosedPuncturedPolygon p)]

local notation "X" => ActualClosedPuncturedPolygon p

/-- Extend the actual punctured developing measure by the original marking,
placing its area on the original closed orbit surface. -/
def actualWPClosedPolygonExtendDevelopingArea (μ : Measure X) : Measure (OrbitSurface Γ) :=
  Measure.map (fun x : X => F x.val) μ

variable (o : ℍ) (ho : F (actualClosedPolygonCenter p) = OrbitSurface.projection Γ o)

private def puncturedMarking_homeomorph :
    X ≃ₜ {q : OrbitSurface Γ // q ≠ OrbitSurface.projection Γ o} :=
  F.subtype (fun x => by
    rw [← ho]
    exact not_congr F.injective.eq_iff.symm)

include ho

section
omit [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [MeasurableSpace X] [BorelSpace X] in
private theorem puncturedMarking_range :
    range (fun x : X => F x.val) = {OrbitSurface.projection Γ o}ᶜ := by
  let E := puncturedMarking_homeomorph Γ p F o ho
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact (E x).property
  · intro hq
    let y : {q : OrbitSurface Γ // q ≠ OrbitSurface.projection Γ o} := ⟨q, hq⟩
    exact ⟨E.symm y, congrArg Subtype.val (E.apply_symm_apply y)⟩

private theorem puncturedMarking_measurableEmbedding :
    MeasurableEmbedding (fun x : X => F x.val) := by
  let E := puncturedMarking_homeomorph Γ p F o ho
  have hS : MeasurableSet ({q : OrbitSurface Γ | q ≠ OrbitSurface.projection Γ o}) :=
    (measurableSet_singleton (OrbitSurface.projection Γ o)).compl
  exact (MeasurableEmbedding.subtype_coe hS).comp E.toMeasurableEquiv.measurableEmbedding

/-- Extending the developing measure gives zero mass at the original marked point. -/
theorem actualWPClosedPolygonExtendDevelopingArea_markedPoint_zero (μ : Measure X) :
    actualWPClosedPolygonExtendDevelopingArea Γ p F μ {OrbitSurface.projection Γ o} = 0 := by
  have hf := puncturedMarking_measurableEmbedding Γ p F o ho
  rw [actualWPClosedPolygonExtendDevelopingArea, hf.map_apply]
  have hEmpty : (fun x : X => F x.val) ⁻¹' {OrbitSurface.projection Γ o} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h : F x.val ∈ range (fun y : X => F y.val) := mem_range_self x
    rw [puncturedMarking_range Γ p F o ho] at h
    exact h hx
  rw [hEmpty, measure_empty]

/-- Extension and restriction identify the developing measure with the
unique measure on the original closed surface which gives zero mass to its marked point. -/
theorem actualWPClosedPolygonExtendDevelopingArea_comap (ν : Measure (OrbitSurface Γ))
    (hNull : ν {OrbitSurface.projection Γ o} = 0) :
    actualWPClosedPolygonExtendDevelopingArea Γ p F
      (Measure.comap (fun x : X => F x.val) ν) = ν := by
  have hf := puncturedMarking_measurableEmbedding Γ p F o ho
  rw [actualWPClosedPolygonExtendDevelopingArea, hf.map_comap, puncturedMarking_range Γ p F o ho]
  apply Measure.restrict_eq_self_of_ae_mem
  exact ae_iff.mpr (by simpa using hNull)

end

/-- At zero defect the extended measure is the original orbit's area on
every Borel set, including the original marked point. -/
theorem actualWPClosedPolygonExtendDevelopingArea_baseline :
    actualWPClosedPolygonExtendDevelopingArea Γ p F
      (Measure.comap (fun x : X => F x.val) (OrbitSurface.area Γ)) = OrbitSurface.area Γ :=
  actualWPClosedPolygonExtendDevelopingArea_comap Γ p F o ho (OrbitSurface.area Γ)
    (actualWPClosedOrbitArea_markedPoint_zero Γ o)

end WP.V5.GenuineChildCut
