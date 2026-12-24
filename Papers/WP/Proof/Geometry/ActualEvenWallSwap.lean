import Papers.WP.Proof.Geometry.ActualEvenWallReflection
import Papers.WP.Proof.Geometry.ActualEvenCanonicalArea

/-! The metric swap of the actual two physical chambers is induced by
one literal upstairs reflection and preserves the entire actual area. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set Metric MeasureTheory Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.ConvexDomain

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C)
  (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
  (hgeo : LocallyGeodesicBoundary C)
local notation "B" => boundary Γ C
local notation "X" => Space Γ C
local notation "E" => wallEvenSL Γ C o ho

variable [Nonempty (boundary Γ C)]

local notation "D" => Metric.GlueSpace (Φ := (Subtype.val : B → X))
  (Ψ := (Subtype.val : B → X)) isometry_subtype_coe isometry_subtype_coe
local notation "L" => Metric.toGlueL (Φ := (Subtype.val : B → X))
  (Ψ := (Subtype.val : B → X)) isometry_subtype_coe isometry_subtype_coe
local notation "R" => Metric.toGlueR (Φ := (Subtype.val : B → X))
  (Ψ := (Subtype.val : B → X)) isometry_subtype_coe isometry_subtype_coe
local notation "S" => WP.Geometry.MetricDouble.swap B

set_option maxHeartbeats 1300000 in
-- The two pushforward measures are compared on the actual metric quotient.
/-- The literal swap preserves the sum of the two original chamber
areas on the actual metric gluing. -/
theorem wallDoubleSwap_measurePreserving :
    letI : MeasurableSpace D := borel D
    letI : BorelSpace D := ⟨rfl⟩
    MeasurePreserving S (wallDoubleArea Γ C) (wallDoubleArea Γ C) := by
  let : MeasurableSpace D := borel D
  let : BorelSpace D := ⟨rfl⟩
  have hL : Measurable L :=
    (Metric.toGlueL_isometry isometry_subtype_coe isometry_subtype_coe).continuous.measurable
  have hR : Measurable R :=
    (Metric.toGlueR_isometry isometry_subtype_coe isometry_subtype_coe).continuous.measurable
  have hS : Measurable S := (S).continuous.measurable
  have hSL : S ∘ L = R := funext (WP.Geometry.MetricDouble.swapMap_sides B).1
  have hSR : S ∘ R = L := funext (WP.Geometry.MetricDouble.swapMap_sides B).2
  refine ⟨hS,?_⟩
  unfold wallDoubleArea
  rw [Measure.map_add _ _ hS,Measure.map_map hS hL,Measure.map_map hS hR,hSL,hSR,add_comm]

/-- The original swap on the genuinely complete canonical quotient. -/
def wallEvenSwap (i : BoundaryWall C) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    OrbitSurface E ≃ᵢ OrbitSurface E := by
  letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let e := wallDoubleEquiv Γ C o ho hi hc hconv hgeo i
  exact e.symm.trans ((S).trans e)

set_option maxHeartbeats 1300000 in
-- The identification transports both metric gluing maps through the source equivalence.
/-- The actual quotient involution interchanges the same two whole
physical copies. -/
theorem wallEvenSwap_sides (i : BoundaryWall C) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    (∀ p : X, wallEvenSwap Γ C o ho hi hc hconv hgeo i
      (wallLeftMap Γ C o ho p) = wallRightMap Γ C o ho i p) ∧
    (∀ p : X, wallEvenSwap Γ C o ho hi hc hconv hgeo i
      (wallRightMap Γ C o ho i p) = wallLeftMap Γ C o ho p) := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let e := wallDoubleEquiv Γ C o ho hi hc hconv hgeo i
  let σ := wallEvenSwap Γ C o ho hi hc hconv hgeo i
  have heL (p : X) : e (L p) = wallLeftMap Γ C o ho p :=
    (wallDoubleMap_sides Γ C o ho hi hc hconv hgeo i).1 p
  have heR (p : X) : e (R p) = wallRightMap Γ C o ho i p :=
    (wallDoubleMap_sides Γ C o ho hi hc hconv hgeo i).2 p
  have hsL (p : X) : σ (wallLeftMap Γ C o ho p) = wallRightMap Γ C o ho i p := by
    rw [← heL p, ← heR p]
    change e (S (e.symm (e (L p)))) = e (R p)
    rw [e.symm_apply_apply]
    exact congrArg e ((WP.Geometry.MetricDouble.swapMap_sides B).1 p)
  have hsR (p : X) : σ (wallRightMap Γ C o ho i p) = wallLeftMap Γ C o ho p := by
    rw [← heL p, ← heR p]
    change e (S (e.symm (e (R p)))) = e (L p)
    rw [e.symm_apply_apply]
    exact congrArg e ((WP.Geometry.MetricDouble.swapMap_sides B).2 p)
  exact ⟨hsL,hsR⟩

set_option maxHeartbeats 1300000 in
-- The projection compares both side representations at the physical seam.
/-- The descended action is the actual wall matrix on every upstairs
point, including points on either representative of the physical seam. -/
theorem wallEvenSwap_project (i : BoundaryWall C) (x : ℍ) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    wallEvenSwap Γ C o ho hi hc hconv hgeo i (OrbitSurface.projection E x) =
      OrbitSurface.projection E (wallReflection C o ho i • x) := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let σ := wallEvenSwap Γ C o ho hi hc hconv hgeo i
  obtain ⟨hsL, hsR⟩ := wallEvenSwap_sides Γ C o ho hi hc hconv hgeo i
  have hm : OrbitSurface.projection E x ∈
      range (wallLeftMap Γ C o ho) ∪ range (wallRightMap Γ C o ho i) := by
    rw [wallMaps_whole_cover Γ C o ho hi hc hconv hgeo i]
    trivial
  change σ (OrbitSurface.projection E x) = _
  rcases hm with ⟨p,hp⟩ | ⟨p,hp⟩
  · obtain ⟨y,rfl⟩ := restrictedProjection_surjective Γ C p
    have he := (wallLeftMap_restricted Γ C o ho y).symm.trans hp
    rw [← hp, hsL, wallRightMap_restricted]
    exact wall_reflect_preserves_even_projection_eq Γ C o ho i he
  · obtain ⟨y,rfl⟩ := restrictedProjection_surjective Γ C p
    have he := (wallRightMap_restricted Γ C o ho i y).symm.trans hp
    rw [← hp, hsR, wallLeftMap_restricted]
    have h := wall_reflect_preserves_even_projection_eq Γ C o ho i he
    simpa only [← mul_smul, wallReflection, reflectionLift_sq,one_smul] using h

set_option maxHeartbeats 1300000 in
-- Area preservation transfers from the metric gluing to the complete quotient.
/-- The actual canonical swap preserves all area on the actual double. -/
theorem wallEvenSwap_measurePreserving (i : BoundaryWall C) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    letI := wallEvenSL_free Γ C hi hc hconv hgeo o ho
    MeasurePreserving (wallEvenSwap Γ C o ho hi hc hconv hgeo i)
      (OrbitSurface.area E) (OrbitSurface.area E) := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  let : MeasurableSpace D := borel D
  let : BorelSpace D := ⟨rfl⟩
  let e := wallDoubleEquiv Γ C o ho hi hc hconv hgeo i
  have hMP := wallDoubleEquiv_measurePreserving Γ C o ho hi hc hconv hgeo i
  let eM : D ≃ᵐ OrbitSurface E := e.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving eM (wallDoubleArea Γ C) (OrbitSurface.area E) := hMP
  have hS := wallDoubleSwap_measurePreserving Γ C
  have hinv := he.symm
  exact he.comp (hS.comp hinv)

end WP.Geometry.HyperbolicModel.ConvexDomain
