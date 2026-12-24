import Papers.WP.Proof.Geometry.ActualGeodesicArcSignedShore
import Papers.WP.Proof.Geometry.ActualOppositeShoreReturnArcs

/-! A consecutive arc with the same original shore signs is the signed
return in the literal midpoint lift, with no changes to its phase. -/

noncomputable section
set_option autoImplicit false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial FiniteCut.MarkedCut

/-- Package the given consecutive physical axis interval with identical
endpoint lifts and a positively shifted, unchanged original parametrization. -/
theorem actual_same_shore_return_at_consecutive_phase
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ w ∈ F, c ≠ w → Disjoint (Classes.trace Δ c) (Classes.trace Δ w))
    (c : Classes.Primitive Δ) (hc : c ∈ F) (a : ℝ → ℍ) (ha : Isometry a)
    (s t : ℝ) (hLt : s < t) (g j : Δ)
    (hS : a s ∈ axisLift Δ c g) (hT : a t ∈ axisLift Δ c j)
    (hInterior : ∀ r ∈ Ioo s t, OrbitSurface.projection Δ (a r) ∉ cutTrace Δ F)
    (hSimple : InjOn (OrbitSurface.projection Δ ∘ a) (Icc s t))
    (hSigns : cutLiftSide Δ (a ((s + t) / 2)) c g = cutLiftSide Δ (a ((s + t) / 2)) c j) :
    let z := a ((s + t) / 2)
    ∃ J : ActualSignedCutReturn Δ F z c,
      J.length = t-s ∧ J.firstLift = g ∧ J.lastLift = j ∧
      ∀ x, J.segment x = a (s+x) := by
  intro z
  let π := OrbitSurface.projection Δ
  have hS' : π (a s) ∈ cutTrace Δ F :=
    ⟨c,hc,(projection_axisLift Δ c g).subset (mem_image_of_mem _ hS)⟩
  have hT' : π (a t) ∈ cutTrace Δ F :=
    ⟨c,hc,(projection_axisLift Δ c j).subset (mem_image_of_mem _ hT)⟩
  obtain ⟨hz,hArc,hF₀,hF₁⟩ :=
    actual_consecutive_geodesic_arc_cut_frontier Δ F a ha s t hLt hInterior hS' hT'
  let L := t-s
  let A (r : ℝ) := a (s+r)
  have hL : 0 < L := sub_pos.mpr hLt
  have hA : Isometry A := ha.comp (isometry_add_left s)
  have hA₁ : A L = a t := by dsimp [A,L]; congr 1; ring
  have hJInj : InjOn (π ∘ A) (Icc 0 L) := by
    intro p hp q hq hEq
    have hP : s+p ∈ Icc s t := ⟨by linarith [hp.1],by linarith [hp.2]⟩
    have hQ : s+q ∈ Icc s t := ⟨by linarith [hq.1],by linarith [hq.2]⟩
    exact add_left_cancel (hSimple hP hQ hEq)
  have hA₀ : A 0 = a s := by simp [A]
  have hOpen (r : ℝ) (hr : r ∈ Ioo 0 L) : A r ∈ cutComponent Δ F z :=
    hArc ⟨s+r,⟨by linarith [hr.1],by linarith [hr.2]⟩,rfl⟩
  let J : ActualSignedCutReturn Δ F z c :=
    ⟨A,hA,L,hL,hJInj,g,j,
      cut_lift_whole_frontier Δ F hs hd z hz c hc g _ hS hF₀,
      cut_lift_whole_frontier Δ F hs hd z hz c hc j _ hT hF₁,
      hA₀.symm ▸ hS,hA₁.symm ▸ hT,hOpen,hSigns⟩
  exact ⟨J,rfl,rfl,rfl,fun _ => rfl⟩

end WP.Geometry.HyperbolicModel.FiniteCut
