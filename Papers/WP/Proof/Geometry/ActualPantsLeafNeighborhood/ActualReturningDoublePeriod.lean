import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ActualInwardCuffPeriod
import Papers.WP.Proof.Geometry.ActualOppositeShoreReturnArcs

/-! An original inward-directed physical cuff keeps its exact period
and simple oriented parametrization in the actual doubled chamber. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open WP.External.HyperbolicPacking PrimitiveAxisBridge ConvexDomain Axial
open WP.V5.Stage1.CoreDoubleSeam

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "hI" => pieceDomain_invariant Δ F z
local notation "hC" => pieceDomain_closed Δ F z
local notation "hK" => pieceDomain_geodesicallyConvex Δ F z
local notation "hG" => pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
local notation "hZ" => component_subset_interior_domain Δ F z (mem_cutComponent Δ F z hz)
local notation "E" => wallEvenSL Γ C z hZ

include hs hd hz in
/-- The explicit original boundary deck belongs to the doubled group.
Thus its entire true period, not only a projected seam label, is retained
in the physical double with the same embedded phase interval. -/
theorem actual_inward_returning_cuff_double_period
    (c : Classes.Primitive Δ) (hc : c ∈ F) (g : Δ)
    (hWall : axisLift Δ c g ⊆ frontier C) (s : ℝ) :
    let : DiscreteTopology E := wallEvenSL_discrete Γ C hI hC hK hG z hZ
    let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hI hC hK hG z hZ
    let u (r : ℝ) := conjugateAxis (actualInwardReturningFrame Δ z c g) (s+r)
    Periodic (OrbitSurface.projection E ∘ u) (Classes.length Δ c) ∧
      InjOn (OrbitSurface.projection E ∘ u) (Ico 0 (Classes.length Δ c)) := by
  dsimp only
  let : DiscreteTopology E := wallEvenSL_discrete Γ C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hI hC hK hG z hZ
  let u (r : ℝ) := conjugateAxis (actualInwardReturningFrame Δ z c g) (s+r)
  let π := OrbitSurface.projection E
  let a := cutLiftAxis Δ c g
  let L := Classes.length Δ c
  let d : Γ := ⟨cutLiftGenerator Δ c g,cutLiftGenerator_mem_pieceGroup Δ F hs hd z hz c hc g hWall⟩
  let dE := wallEvenSLInclusion Γ C z hZ d
  have hPer : Periodic (π ∘ a) L := by
    intro t
    change π (a (t+L)) = π (a t)
    calc
      π (a (t+L)) = π ((dE : SL(2, ℝ)) • a t) :=
        congrArg π (cutLiftGenerator_translates Δ c g t).symm
      _ = π (a t) := OrbitSurface.projection_smul E dE _
  have hu : Isometry u :=
    (isometry_conjugateAxis (actualInwardReturningFrame Δ z c g)).comp (isometry_add_left s)
  have hRange : range u = axisLift Δ c g := by
    rw [← actual_inward_returning_frame_range Δ z c g]
    have ht : Surjective (fun r : ℝ => s+r) := fun r => ⟨r-s,by ring⟩
    change range (conjugateAxis (actualInwardReturningFrame Δ z c g) ∘
      (fun r : ℝ => s+r)) = _
    exact ht.range_comp _
  have hRangeSub : range u ⊆ range a := by
    rw [hRange,cutLiftAxis_range]
  have hMem (t : ℝ) : u t ∈ C := (hC).frontier_subset (hWall (hRange ▸ mem_range_self t))
  refine ⟨?_,?_⟩
  · obtain ⟨q,hq | hq⟩ := actual_coincident_axis_parameters a u (cutLiftAxis_isometry Δ c g)
      hu hRangeSub
    · intro t
      change π (u (t+L)) = π (u t)
      rw [hq,hq,← add_assoc]
      exact hPer _
    · intro t
      change π (u (t+L)) = π (u t)
      rw [hq,hq,show q-(t+L) = q-t-L by ring]
      exact hPer.sub_eq _
  · intro x hx y hy he
    have h := actual_closed_piece_ambient_projection_eq_of_double_eq Δ F hs hd z hz
      (u x) (u y) (hMem x) (hMem y) he
    exact (actual_inward_returning_cuff_period Δ z c g s (hs c hc)).2 hx hy h

end WP.Geometry.HyperbolicModel.FiniteCut
