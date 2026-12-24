import Papers.WP.Proof.Geometry.ActualFiniteCutSideStabilizer
import Mathlib.Topology.Connected.Clopen

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Local.BoundaryWords
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut

variable (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
  (F : Finset (Classes.Primitive Delta))
  (hs : ∀ c ∈ F, Set.InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
    (Ico 0 (Classes.length Delta c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
  (z : ℍ) (hz : z ∈ cutOpen Delta F)

include hs hd hz

/-- A real cut lift is clopen within the real core frontier. Actual local
finiteness/simple-disjointness isolate its points; no generic covering or
paper support conclusion is assumed. -/
theorem cutLine_frontier_clopen (c : Classes.Primitive Delta) (hc : c ∈ F) (gamma : Delta) :
    IsClopen {x : frontier (pieceDomain Delta F z) | x.val ∈ axisLift Delta c gamma} := by
  constructor
  · exact (axisLift_closed Delta c gamma).preimage continuous_subtype_val
  · apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨r,hr,hLine⟩ := cut_line_neighborhood Delta F hs hd (axisLift Delta c gamma)
      ⟨c,hc,gamma,rfl⟩ x.val hx
    refine ⟨r,hr,?_⟩
    intro y hy
    have hyB : y.val ∈ ball x.val r := hy
    exact (hLine.subset ⟨hyB,pieceDomain_frontier_subset_cut Delta F z hz y.property⟩).2

/-- Every ACTUAL connected frontier subset lies on one whole real cut line.
The line is also proved to lie in this same frontier. -/
theorem preconnected_frontier_subset_line (A : Set ℍ) (hA : A ⊆ frontier (pieceDomain Delta F z))
    (hConnected : IsPreconnected A) (hNonempty : A.Nonempty) :
    ∃ (c : Classes.Primitive Delta) (_hc : c ∈ F) (gamma : Delta),
      A ⊆ axisLift Delta c gamma ∧ axisLift Delta c gamma ⊆ frontier (pieceDomain Delta F z) := by
  obtain ⟨x,hx⟩ := hNonempty
  have hxCut := pieceDomain_frontier_subset_cut Delta F z hz (hA hx)
  obtain ⟨L,hLF,hxL⟩ := Set.mem_iUnion₂.mp ((upstairsCut_eq_union Delta F).subset hxCut)
  obtain ⟨c,hc,gamma,rfl⟩ := hLF
  let f : A → frontier (pieceDomain Delta F z) := fun a => ⟨a.val,hA a.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  let : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp hConnected
  have hRange := (isPreconnected_range hf).subset_isClopen
    (cutLine_frontier_clopen Delta F hs hd z hz c hc gamma)
    ⟨f ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩,hxL⟩
  refine ⟨c,hc,gamma,?_,cut_lift_whole_frontier Delta F hs hd z hz c hc gamma x hxL (hA hx)⟩
  intro y hy
  exact hRange (Set.mem_range_self (⟨y,hy⟩ : A))

end WP.V5.Local.BoundaryWords
