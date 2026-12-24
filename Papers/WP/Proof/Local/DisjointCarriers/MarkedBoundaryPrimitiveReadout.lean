import Papers.WP.Proof.Local.CoreSL.CutBoundaryCatalog
import Papers.WP.Proof.Local.ActualCutComponentFamily.Boundary
import Papers.WP.Proof.Topology.ActualMarkedCutGraphConnected
import Papers.WP.Proof.Geometry.ActualCoreAmbientCut.AxisClass

/-! A transported original marked cuff is identified in the canonical
factory by its lifted wall and its actual half-side. This is a conjugacy
in the intrinsic chamber group. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP.External.HyperbolicPacking WP.V5.Local.CoreSL
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open FiniteCut.GlobalFactory FiniteCut.IntrinsicBoundary ConvexDomain WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {n r : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Function.Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
    (Ico 0 (Classes.length Δ (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤)
  (β : Fin n ≃ ParabolicCuspClass Δ)
  (c : Fin (cutData Δ κ hi hs hd hf β).components)

local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "v" => (componentEquiv Δ κ hi hs hd hf β).symm c
local notation "z" => GlobalFactory.lift Δ F v
local notation "hz" => lift_mem Δ F v
local notation "Γ" => pieceGroup Δ F z

/-- A primitive whose axis is the labelled factory wall represents the
original boundary's intrinsic primitive class. -/
theorem factory_boundary_conjugate_of_signed_lift
    (j : Fin (pieceAt Δ κ hi hs hd hf β c).model.boundaries)
    (e : Fin r) (d : Δ)
    (hL : axisLift Δ (κ e) d ⊆ frontier (pieceDomain Δ F z))
    (hLabel : (halfSideEquiv Δ κ hi hs hd hf β c j).val =
      (e,finTwoEquiv.symm (cutLiftSide Δ z (κ e) d)))
    (a : PrimitiveAxis (DeckGroup Γ) univ)
    (hAxis : range a.axis = axisLift Δ (κ e) d) :
    let k := physicalIndex Δ F z hz hf hS hD j
    let i := (cutBoundaryIndex Δ F hS hD z hz).symm k
    conjugateOrInverse a.deck (cutBoundaryAxis Δ F hS hD z hz i).deck := by
  intro k i
  let b : BoundaryCutLift Δ F z := ⟨(orderedCutEquiv Δ κ hi e,d),hL⟩
  have hSigned : markedSideEquiv Δ κ hi hs hd ⟨v,boundaryCutLiftComponent Δ F z b⟩ =
      (e,finTwoEquiv.symm (cutLiftSide Δ z (κ e) d)) := by
    rw [original_lift_half_label Δ κ hi hs hd v b]
    change ((orderedCutEquiv Δ κ hi).symm (orderedCutEquiv Δ κ hi e),
      finTwoEquiv.symm (cutLiftSide Δ z (κ e) d)) = _
    rw [Equiv.symm_apply_apply]
  have hk := (halfSideEquiv_forward Δ κ hi hs hd hf β c j).symm.trans
    (hLabel.trans hSigned.symm)
  have hPair := (markedSideEquiv Δ κ hi hs hd).injective hk
  have hK : k = boundaryCutLiftComponent Δ F z b := by
    exact eq_of_heq ((Sigma.mk.inj_iff.mp hPair).2)
  have hClass : componentPrimitive Δ F z hz hS hD k = liftBoundaryClass Δ F z hz hS hD b := by
    apply boundaryClassComponent_injective Γ (pieceDomain Δ F z)
      (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
      (pieceDomain_locallyGeodesicBoundary Δ F hS hD z hz)
    rw [componentPrimitive_component,liftBoundaryClass_component,hK]
  have hClass' : cutBoundaryClass Δ F hS hD z hz i = liftBoundaryClass Δ F z hz hS hD b := by
    dsimp only [cutBoundaryClass,i]
    rw [Equiv.apply_symm_apply]
    exact hClass
  let u := cutLiftPrimitiveAxis Δ F hS hD z hz (κ e) (orderedCutEquiv Δ κ hi e).property d hL
  have hRange : range u.axis = axisLift Δ (κ e) d := cutLiftAxis_range Δ (κ e) d
  apply (Classes.class_eq_iff Γ a _).mp
  rw [cutBoundaryAxis, Classes.class_representative,hClass']
  change Classes.classOf Γ a = Classes.classOf Γ u
  apply WP.V5.Stage1.CoreAmbientCut.class_eq_of_translated_axis Γ a u 1
  intro x hx
  simpa only [one_smul,hAxis,hRange] using hx

end WP.V5.Stage1.DisjointCarriers
