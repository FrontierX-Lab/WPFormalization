import Papers.WP.Proof.Topology.ActualFiniteCutOriginalCellularEuler
import Papers.WP.Proof.External.ShortFillingGeometry

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.IntrinsicBoundary

open PrimitiveAxisBridge ConvexDomain Axial Axial.Periods FreeLoops OriginalBD
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "B" => borderedGeometry Δ F z hz hf hs hd
local notation "hI" => pieceDomain_invariant Δ F z
local notation "hC" => pieceDomain_closed Δ F z
local notation "hG" => pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz

/-- Each actual cut lift supplies an original primitive boundary class, without compact Q. -/
def liftBoundaryClass (i : BoundaryCutLift Δ F z) : BoundaryPrimitiveClass Γ C := by
  let u := cutLiftPrimitiveAxis Δ F hs hd z hz i.val.1.val i.val.1.property i.val.2 i.property
  refine ⟨Classes.classOf Γ u, ?_⟩
  rw [Classes.trace_classOf]
  rintro _ ⟨x, hx, rfl⟩
  rw [← mem_preimage, preimage_frontier Γ C hI]
  exact i.property ((cutLiftAxis_range Δ i.val.1.val i.val.2) ▸ hx)

theorem liftBoundaryClass_component (i : BoundaryCutLift Δ F z) :
    boundaryClassComponent Γ C hI hC (liftBoundaryClass Δ F z hz hs hd i) =
      boundaryCutLiftComponent Δ F z i := by
  apply ConnectedComponents.coe_eq_coe'.mpr
  have hp : (boundaryCutLiftPoint Δ F z i).val.val ∈
      Classes.trace Γ (liftBoundaryClass Δ F z hz hs hd i).val := by
    change _ ∈ Classes.trace Γ (Classes.classOf Γ
      (cutLiftPrimitiveAxis Δ F hs hd z hz i.val.1.val i.val.1.property i.val.2 i.property))
    rw [Classes.trace_classOf]
    obtain ⟨t, ht⟩ := (cutLiftAxis_range Δ i.val.1.val i.val.2).symm ▸
      ((axisLift_eq_normalized Δ i.val.1.val i.val.2).symm ▸ mem_range_self 0)
    exact ⟨_, ⟨t, ht⟩, rfl⟩
  have hp' : boundaryCutLiftPoint Δ F z i ∈ connectedComponent
      (boundaryClassPoint Γ C hI hC (liftBoundaryClass Δ F z hz hs hd i)) := by
    rw [← boundaryClassTrace_component Γ C hI hC hG]
    exact hp
  rw [← connectedComponent_eq hp']
  exact mem_connectedComponent

include hz hs hd in
/-- The genuine proper finite-cut version: surjectivity uses the original finite lift catalog. -/
theorem physicalClassComponent_surjective :
    Function.Surjective (boundaryClassComponent Γ C hI hC) := by
  intro k
  obtain ⟨i, hi⟩ := boundaryCutLiftComponent_surjective Δ F hs hd z hz k
  exact ⟨liftBoundaryClass Δ F z hz hs hd i,
    (liftBoundaryClass_component Δ F z hz hs hd i).trans hi⟩

/-- True physical circles and all original primitive boundary classes of the same proper Q. -/
def physicalComponentsEquivPrimitive :
    ConnectedComponents (boundary Γ C) ≃ BoundaryPrimitiveClass Γ C :=
  (Equiv.ofBijective (boundaryClassComponent Γ C hI hC)
    ⟨boundaryClassComponent_injective Γ C hI hC hG,
      physicalClassComponent_surjective Δ F z hz hs hd⟩).symm

/-- The catalog keeps the actual chosen cut lift, not merely a cardinal reindexing. -/
def componentPrimitive (k : ConnectedComponents (boundary Γ C)) : BoundaryPrimitiveClass Γ C :=
  liftBoundaryClass Δ F z hz hs hd (boundaryComponentLift Δ F hs hd z hz k)

theorem componentPrimitive_component (k : ConnectedComponents (boundary Γ C)) :
    boundaryClassComponent Γ C hI hC (componentPrimitive Δ F z hz hs hd k) = k :=
  (liftBoundaryClass_component Δ F z hz hs hd _).trans
    (boundaryComponentLift_spec Δ F hs hd z hz k)

theorem componentPrimitive_injective : Function.Injective (componentPrimitive Δ F z hz hs hd) := by
  intro k l he
  simpa only [componentPrimitive_component] using
    congrArg (boundaryClassComponent Γ C hI hC) he

def physicalIndex : Fin (B).boundaries ≃ ConnectedComponents (boundary Γ C) := by
  letI := finite_cut_boundary_components Δ F hs hd z hz
  letI := Fintype.ofFinite (ConnectedComponents (boundary Γ C))
  exact (Fintype.equivFinOfCardEq (by
    change Fintype.card (ConnectedComponents (boundary Γ C)) = Nat.card _
    exact Nat.card_eq_fintype_card.symm)).symm

def physicalCurve (j : Fin (B).boundaries) : (B).curves.Primitive :=
  (componentPrimitive Δ F z hz hs hd (physicalIndex Δ F z hz hf hs hd j)).val

theorem physicalCurve_injective : Function.Injective (physicalCurve Δ F z hz hf hs hd) := by
  intro i j he
  apply (physicalIndex Δ F z hz hf hs hd).injective
  apply componentPrimitive_injective Δ F z hz hs hd
  exact Subtype.ext he

theorem curveParam_value (c : (B).curves.Primitive) (t : ℝ) :
    (curveParam B c t).val = OrbitSurface.projection Γ ((Classes.representative Γ c).axis t) :=
  finiteCutQuotientSurface_project_value Δ hf F hs hd z hz _
    ((finiteCutAxis Δ hf F hs hd z hz c).in_domain t)

/-- Raw boundary fibers give SimpleTrace for the original chosen class representative. -/
theorem boundaryClass_simple (c : BoundaryPrimitiveClass Γ C) : SimpleTrace B c.val := by
  let u := Classes.representative Γ c.val
  have hinj : InjOn (OrbitSurface.projection Γ ∘ u.axis) (Ico 0 u.period) := by
    apply injOn_Ico_of_period_congruence _ _ u.period_pos
    intro s t he
    have hfib := (raw_boundary_axis_fiber Γ C hI hG u.axis u.isometry (classAxisFrame Γ c.val)
      (boundary_class_frame_subset Γ C hI c) (classAxisFrame_range Γ c.val) s t).mp he
    obtain ⟨n, hn⟩ := (primitiveAxis_periodic_iff Γ u (t - s)).mp
      (projected_periodic_of_mem_shifts Γ u.axis hfib)
    exact ⟨n, by linarith only [hn]⟩
  intro s hs' t ht he
  apply hinj hs' ht
  exact (curveParam_value Δ F z hz hf hs hd c.val s).symm.trans
    ((congrArg Subtype.val he).trans (curveParam_value Δ F z hz hf hs hd c.val t))

theorem intrinsicBoundary_eq : intrinsicBoundary B = boundary Γ C := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (Q).project x ∈ boundary Γ C
    change ((Q).project x).val ∈ frontier (imageDomain Γ C)
    rw [finiteCutQuotientSurface_project_value Δ hf F hs hd z hz x
      ((frontier_subset_closure.trans_eq (pieceDomain_closed Δ F z).closure_eq) hx)]
    rw [← mem_preimage, preimage_frontier Γ C hI]
    exact hx
  · intro hp
    obtain ⟨x, hx⟩ := (boundaryProjection_openQuotient Γ C hI hC).surjective ⟨p, hp⟩
    refine ⟨x, x.property, ?_⟩
    apply Subtype.ext
    change ((Q).project x).val = p.val
    rw [finiteCutQuotientSurface_project_value Δ hf F hs hd z hz x
      ((frontier_subset_closure.trans_eq (pieceDomain_closed Δ F z).closure_eq) x.property)]
    exact congrArg (fun q : boundary Γ C => q.val.val) hx

theorem physicalCurve_trace_component (j : Fin (B).boundaries) :
    {p : boundary Γ C | p.val ∈ (B).curves.trace (physicalCurve Δ F z hz hf hs hd j)} =
      {p | ConnectedComponents.mk p = physicalIndex Δ F z hz hf hs hd j} := by
  let c := componentPrimitive Δ F z hz hs hd (physicalIndex Δ F z hz hf hs hd j)
  have he : ∀ p : boundary Γ C, p.val ∈ (B).curves.trace c.val ↔
      p.val.val ∈ Classes.trace Γ c.val := by
    intro p
    constructor
    · intro hp
      exact (finiteCutTrace_values Δ hf F hs hd z hz c.val) ▸ ⟨p.val, hp, rfl⟩
    · intro hp
      obtain ⟨q, hq, heq⟩ := (finiteCutTrace_values Δ hf F hs hd z hz c.val).symm ▸ hp
      exact (Subtype.ext heq : q = p.val) ▸ hq
  ext p
  change p.val ∈ (B).curves.trace c.val ↔
    ConnectedComponents.mk p = physicalIndex Δ F z hz hf hs hd j
  rw [he p]
  change p ∈ {q : boundary Γ C | q.val.val ∈ Classes.trace Γ c.val} ↔ _
  rw [boundaryClassTrace_component Γ C hI hC hG]
  rw [← componentPrimitive_component Δ F z hz hs hd (physicalIndex Δ F z hz hf hs hd j)]
  exact ConnectedComponents.coe_eq_coe'.symm

theorem physicalCurve_disjoint (i j : Fin (B).boundaries) (hij : i ≠ j) :
    Disjoint ((B).curves.trace (physicalCurve Δ F z hz hf hs hd i))
      ((B).curves.trace (physicalCurve Δ F z hz hf hs hd j)) := by
  apply Set.disjoint_left.mpr
  intro p hi hj
  have hp : p ∈ boundary Γ C := by
    have hval : p.val ∈ Classes.trace Γ
        (componentPrimitive Δ F z hz hs hd (physicalIndex Δ F z hz hf hs hd i)).val :=
      (finiteCutTrace_values Δ hf F hs hd z hz _) ▸ ⟨p, hi, rfl⟩
    exact (componentPrimitive Δ F z hz hs hd _).property hval
  have he (j : Fin (B).boundaries) (hj : p ∈ (B).curves.trace
      (physicalCurve Δ F z hz hf hs hd j)) :=
    (physicalCurve_trace_component Δ F z hz hf hs hd j).subset (show ⟨p, hp⟩ ∈ _ from hj)
  exact hij ((physicalIndex Δ F z hz hf hs hd).injective ((he i hi).symm.trans (he j hj)))

theorem physicalCurve_cover :
    (⋃ j, (B).curves.trace (physicalCurve Δ F z hz hf hs hd j)) = intrinsicBoundary B := by
  rw [intrinsicBoundary_eq]
  ext p
  constructor
  · intro hp
    obtain ⟨j, hj⟩ := mem_iUnion.mp hp
    have hv : p.val ∈ Classes.trace Γ
        (componentPrimitive Δ F z hz hs hd (physicalIndex Δ F z hz hf hs hd j)).val :=
      (finiteCutTrace_values Δ hf F hs hd z hz _) ▸ ⟨p, hj, rfl⟩
    exact (componentPrimitive Δ F z hz hs hd _).property hv
  · intro hp
    let j := (physicalIndex Δ F z hz hf hs hd).symm (ConnectedComponents.mk ⟨p, hp⟩)
    apply mem_iUnion.mpr
    refine ⟨j, ?_⟩
    exact (physicalCurve_trace_component Δ F z hz hf hs hd j).superset
      (show ConnectedComponents.mk ⟨p, hp⟩ = physicalIndex Δ F z hz hf hs hd j by
        exact ((physicalIndex Δ F z hz hf hs hd).apply_symm_apply _).symm)

/-- Original BoundaryRealization, on the same B and all true physical boundary components. -/
def boundaryRealization : BoundaryRealization B where
  curve := physicalCurve Δ F z hz hf hs hd
  injective := physicalCurve_injective Δ F z hz hf hs hd
  simple j := boundaryClass_simple Δ F z hz hf hs hd
    (componentPrimitive Δ F z hz hs hd (physicalIndex Δ F z hz hf hs hd j))
  disjoint := physicalCurve_disjoint Δ F z hz hf hs hd
  cover := physicalCurve_cover Δ F z hz hf hs hd

theorem physicalCurve_original (j : Fin (B).boundaries) :
    let i := boundaryComponentLift Δ F hs hd z hz (physicalIndex Δ F z hz hf hs hd j)
    (boundaryRealization Δ F z hz hf hs hd).curve j =
      originalBoundaryPrimitive Δ F hs hd z hz i.val.1.val i.val.1.property
        i.val.2 i.property := rfl

theorem physicalCurve_period (j : Fin (B).boundaries) :
    let i := boundaryComponentLift Δ F hs hd z hz (physicalIndex Δ F z hz hf hs hd j)
    (B).curves.length ((boundaryRealization Δ F z hz hf hs hd).curve j) =
      Classes.length Δ i.val.1.val :=
  originalBoundaryPrimitive_length Δ hf F hs hd z hz _ _ _ _

end WP.Geometry.HyperbolicModel.FiniteCut.IntrinsicBoundary
