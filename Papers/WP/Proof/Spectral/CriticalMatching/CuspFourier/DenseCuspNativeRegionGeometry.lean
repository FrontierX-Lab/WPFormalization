import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspNativePenaltyInfimum

/-! The actual closure, frontier lengths and area of every native
competitor in the Appendix R.2 infimum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Stage1.DenseCuspZero.NativePenaltyRegion

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
open WP.V5.Local.ConformalWitness.AnchoredHull

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (R : NativePenaltyRegion Δ)

local notation "F" => orderedCut Δ R.waist
local notation "K" => componentImage Δ F R.centre
local notation "Q" => OrbitSurface Δ

/-- The closed region has the selected component as its genuine interior.
Each given waist lies in its actual boundary. -/
theorem interior_frontier :
    interior R.region = K ∧ frontier R.region = cutTrace Δ F := by
  classical
  have hK := componentImage_open Δ F R.centre
  have hClose : IsClosed R.region := isClosed_closure
  have hKsub : K ⊆ interior R.region := interior_maximal subset_closure hK
  have hFrontSub : frontier R.region ⊆ cutTrace Δ F := by
    intro x hx
    have hCloseX : x ∈ R.region := by simpa only [hClose.closure_eq] using hx.1
    have hKFront : x ∈ frontier K := ⟨hCloseX, fun h => hx.2 (hKsub (interior_subset h))⟩
    obtain ⟨e, _, he⟩ := mem_frontier_componentImage_exists_side_vertex Δ R.waist
      R.injective R.simple R.disjoint R.centre hKFront
    exact ⟨R.waist e.1, Finset.mem_image.mpr ⟨e.1, Finset.mem_univ _, rfl⟩, he⟩
  have hTraceFront : cutTrace Δ F ⊆ frontier R.region := by
    rintro x ⟨a, ha, hx⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hb, hUnique⟩ := R.connectedSide j
    let w := sideVertex Δ R.waist R.injective R.simple R.disjoint (j,b.rev)
    have hNe : w ≠ R.centre := by
      intro he
      have hb' := hUnique b.rev he
      fin_cases b <;> simp at hb'
    let L := componentImage Δ F w
    have hDisjoint : Disjoint K L := componentImages_disjoint Δ F hNe.symm
    have hLa : IsOpen L := componentImage_open Δ F w
    have hXK : x ∈ closure K := frontier_subset_closure (hb ▸
      trace_subset_frontier_side_vertex Δ R.waist R.injective R.simple R.disjoint (j,b) hx)
    have hXL : x ∈ closure L := frontier_subset_closure
      (trace_subset_frontier_side_vertex Δ R.waist R.injective R.simple R.disjoint (j,b.rev) hx)
    refine ⟨subset_closure hXK, fun hInt => ?_⟩
    obtain ⟨y, hyInt, hyL⟩ := mem_closure_iff_nhds.mp hXL (interior R.region)
      (isOpen_interior.mem_nhds hInt)
    have hyK : y ∈ closure K := interior_subset hyInt
    obtain ⟨z, hzL, hzK⟩ := mem_closure_iff_nhds.mp hyK L (hLa.mem_nhds hyL)
    exact Set.disjoint_left.mp hDisjoint hzK hzL
  have hIntSub : interior R.region ⊆ K := by
    intro x hx
    have hxCut : x ∈ complement Δ F := fun hc => (hTraceFront hc).2 hx
    let p : complement Δ F := ⟨x,hxCut⟩
    let v := ConnectedComponents.mk p
    have hxV : x ∈ componentImage Δ F v := (componentImage_iff Δ F v p).mpr rfl
    have hxK : x ∈ closure K := interior_subset hx
    obtain ⟨y, hyV, hyK⟩ := mem_closure_iff_nhds.mp hxK (componentImage Δ F v)
      ((componentImage_open Δ F v).mem_nhds hxV)
    have hv : v = R.centre := by
      by_contra h
      exact Set.disjoint_left.mp (componentImages_disjoint Δ F h) hyV hyK
    exact hv ▸ hxV
  exact ⟨Subset.antisymm hIntSub hKsub, Subset.antisymm hFrontSub hTraceFront⟩

/-- The perimeter in the native infimum equals the sum of precisely the
specified distinct original geodesic lengths. -/
theorem perimeter_eq : (Measure.hausdorffMeasure 1 (frontier R.region) : ℝ≥0∞) =
    ENNReal.ofReal (∑ i, Classes.length Δ (R.waist i)) := by
  classical
  have hSet : frontier R.region = ⋃ i, Classes.trace Δ (R.waist i) := by
    rw [(interior_frontier Δ R).2]
    ext p
    change (∃ j ∈ F, p ∈ Classes.trace Δ j) ↔ _
    constructor
    · rintro ⟨a, ha, hpa⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact mem_iUnion.mpr ⟨i, hpa⟩
    · intro hp
      obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      exact ⟨R.waist i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩
  have hMeas (i : Fin R.rank) : MeasurableSet (Classes.trace Δ (R.waist i)) := by
    rw [FiniteCut.trace_eq_projection_fundamentalSegment]
    exact ((FiniteCut.fundamentalSegment_compact Δ (R.waist i)).image
      (OrbitSurface.continuous_projection Δ)).measurableSet
  rw [hSet, measure_iUnion R.disjoint hMeas, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => (Classes.length_pos _ _).le)]
  exact Finset.sum_congr rfl (fun i _ => simple_primitive_waist_h1_eq_length _ _ (R.simple i))

end WP.V5.Stage1.DenseCuspZero.NativePenaltyRegion
