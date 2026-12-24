import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualChosenSeamEndLimits
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PantsGraphCuspSlides

/-! The true labelled slots of an original pants vertex are exactly
its actual compact-core cusps and physical marked half-circles. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open FiniteCut.MarkedCut FiniteCut.GlobalFactory FiniteCut.PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable {n r : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
variable (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
  (Ico 0 (Classes.length Δ (κ i))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "F" => orderedCut Δ κ
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "α" => componentEquiv Δ κ hi hs hd hf β
local notation "I" s:max => sideVertex Δ κ hi hs hd s
local notation "z" s:max => GlobalFactory.lift Δ F (I s)

/-- Convert the marked compact-core circle on a true labelled side
into the same actual cusp or ordered native physical half-edge. -/
def nativeMarkedShoreLabels (s : Fin r × Fin 2) :
    markedIndex Δ F (z s) ≃ (D).Boundary ((D).edgeVertex s) :=
  (Equiv.sumComm _ _).trans
    (((markedCuspFiber Δ F β (I s)).trans
      (Equiv.subtypeEquivRight (fun _ => (α).injective.eq_iff.symm))).sumCongr
    ((sideFiberEquiv Δ κ hi hs hd (I s)).trans
      (Equiv.subtypeEquivRight (fun _ => (α).injective.eq_iff.symm))))

/-- The original retained seam itself is the literal designated half-edge. -/
theorem nativeMarkedShoreLabels_retained_seam (s : Fin r × Fin 2) :
    nativeMarkedShoreLabels Δ κ hi hs hd hf β s
      (.inl ((markedSideEquiv Δ κ hi hs hd).symm s).2) = .inr ⟨s,rfl⟩ := by
  have h := (markedSideEquiv Δ κ hi hs hd).apply_symm_apply s
  -- The marked component side equivalence and the global side map share the same forward map.
  refine congrArg Sum.inr (Subtype.ext ?_)
  change markedSideEquiv Δ κ hi hs hd ⟨I s,((markedSideEquiv Δ κ hi hs hd).symm s).2⟩ = s
  exact h

#print axioms nativeMarkedShoreLabels_retained_seam

end WP.V5.BoundaryRelabelProposal
