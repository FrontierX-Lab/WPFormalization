import Papers.WP.Proof.Local.BoundaryWords.Hull

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Local.AnnularHull
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut

variable (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
  (F : Finset (Classes.Primitive Delta))
  (hs : ∀ c ∈ F, Set.InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
    (Ico 0 (Classes.length Delta c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))

include hs hd

/-- Every real axis lift is clopen in the WHOLE actual simple-disjoint
upstairs cut. This uses the true local finite-cut line isolation. -/
theorem cutLine_clopen (c : Classes.Primitive Delta) (hc : c ∈ F) (gamma : Delta) :
    IsClopen {x : upstairsCut Delta F | x.val ∈ axisLift Delta c gamma} := by
  constructor
  · exact (axisLift_closed Delta c gamma).preimage continuous_subtype_val
  · apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨r,hr,hLine⟩ := cut_line_neighborhood Delta F hs hd (axisLift Delta c gamma)
      ⟨c,hc,gamma,rfl⟩ x.val hx
    refine ⟨r,hr,?_⟩
    intro y hy
    exact (hLine.subset ⟨hy,y.property⟩).2

/-- Any nonempty preconnected subset of the whole true upstairs cut lives
on ONE complete line. No ambient finite area or source support is assumed. -/
theorem preconnected_cut_subset_line (A : Set ℍ) (hA : A ⊆ upstairsCut Delta F)
    (hConnected : IsPreconnected A) (hNonempty : A.Nonempty) :
    ∃ (c : Classes.Primitive Delta) (_hc : c ∈ F) (gamma : Delta), A ⊆ axisLift Delta c gamma := by
  obtain ⟨x,hx⟩ := hNonempty
  obtain ⟨L,hLF,hxL⟩ := Set.mem_iUnion₂.mp ((upstairsCut_eq_union Delta F).subset (hA hx))
  obtain ⟨c,hc,gamma,rfl⟩ := hLF
  let f : A → upstairsCut Delta F := fun a => ⟨a.val,hA a.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  let : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp hConnected
  have hRange := (isPreconnected_range hf).subset_isClopen
    (cutLine_clopen Delta F hs hd c hc gamma) ⟨f ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩,hxL⟩
  exact ⟨c,hc,gamma,fun y hy => hRange (Set.mem_range_self (⟨y,hy⟩ : A))⟩

end WP.V5.Local.AnnularHull
