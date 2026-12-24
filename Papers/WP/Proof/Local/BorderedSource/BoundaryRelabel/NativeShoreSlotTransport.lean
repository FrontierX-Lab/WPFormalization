import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeMarkedShoreLabels
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ChosenShoreNativeSlotReadout

/-! A marked exterior end keeps its original cusp or signed half-side index
when the actual native waist is replaced. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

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
local notation "hz" s:max => lift_mem Δ F (I s)
local notation "L" s:max => nativeMarkedShoreLabels Δ κ hi hs hd hf β s
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd

/-- Marked ends enumerate exactly the ambient slots incident to the
original ordered native side. -/
def nativeMarkedShoreSlotEquiv (e : Fin r × Fin 2) :
    markedIndex Δ F (z e) ≃ {x : Slot n r // multicurveIncidence D x = (D).edgeVertex e} :=
  (L e).trans
    { toFun := fun m => match m with
        | .inl i => ⟨.inl i.val,i.property⟩
        | .inr j => ⟨.inr j.val,j.property⟩
      invFun := fun x => match x with
        | ⟨.inl i,hi⟩ => .inl ⟨i,hi⟩
        | ⟨.inr j,hj⟩ => .inr ⟨j,hj⟩
      left_inv := by intro x; rcases x with ⟨i,hi⟩ | ⟨j,hj⟩ <;> rfl
      right_inv := by intro x; rcases x with ⟨i | j,h⟩ <;> rfl }

local notation "Q" e:max => nativeMarkedShoreSlotEquiv Δ κ hi hs hd hf β e

/-- The designated seam reads the exact original ordered half-side. -/
theorem nativeMarkedShoreSlotEquiv_seam (e : Fin r × Fin 2) :
    ((Q e) (.inl ((markedSideEquiv Δ κ hi hs hd).symm e).2)).val = .inr e := by
  unfold nativeMarkedShoreSlotEquiv
  simp only [Equiv.trans_apply,nativeMarkedShoreLabels_retained_seam]
  rfl

/-- Ambient labels of the measured four-ended readout in the new cut. -/
theorem original_exterior_marked_slot_reads_new_incidence
    (e : Fin r × Fin 2)
    (κ' : Fin r → Classes.Primitive Δ) (hi' : Injective κ')
    (hs' : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ' i)).axis)
      (Ico 0 (Classes.length Δ (κ' i))))
    (hd' : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ' i)) (Classes.trace Δ (κ' j)))
    (m : markedIndex Δ F (z e)) (v : Components Δ (orderedCut Δ κ'))
    (hKeep : ∀ j, ((Q e) m).val = .inr j → κ' j.1 = κ j.1)
    (h : OriginalShoreEndReadsVertex Δ F (z e) (hz e) hS hD (orderedCut Δ κ')
      (orderedCut_simple Δ κ' hs') (orderedCut_disjoint Δ κ' hd') m v) :
    let D' := cutData Δ κ' hi' hs' hd' hf β
    let α' := componentEquiv Δ κ' hi' hs' hd' hf β
    multicurveIncidence D' ((Q e) m).val = α' v := by
  intro D' α'
  cases m with
  | inr c =>
    let j := (markedCuspFiber Δ F β (I e) c).val
    have hEq : β j = finiteCutCuspClassMap Δ F (z e) (hz e) c :=
      markedCuspFiber_forward Δ F β (I e) c
    change α' (GlobalFactory.cuspVertex Δ (orderedCut Δ κ') (β j)) = α' v
    rw [hEq]
    exact congrArg α' h
  | inl q =>
    let j := markedSideEquiv Δ κ hi hs hd ⟨I e,q⟩
    let u := finiteCutSideEmbedding Δ F hS hD (z e) (hz e) q
    have hK : κ' j.1 = κ j.1 := hKeep j rfl
    have hU : κ j.1 = u.1.val := markedSideEquiv_forward Δ κ hi hs hd (I e) q
    have hSign : finTwoEquiv j.2 = u.2 := finTwoEquiv.apply_symm_apply _
    let F' := orderedCut Δ κ'
    have hMem : u.1.val ∈ F' := by
      rw [←hU,←hK]
      exact (orderedCutEquiv Δ κ' hi' j.1).property
    let q' := (globalSideEquiv Δ F' (orderedCut_simple Δ κ' hs') (orderedCut_disjoint Δ κ' hd')).symm
      (⟨u.1.val,hMem⟩,u.2)
    have hq : q'.1 = v := h hMem
    have hOrdered : markedSideEquiv Δ κ' hi' hs' hd' q' = j := by
      unfold markedSideEquiv
      rw [Equiv.trans_apply,Equiv.apply_symm_apply]
      apply Prod.ext
      · apply (orderedCutEquiv Δ κ' hi').injective
        change (orderedCutEquiv Δ κ' hi') ((orderedCutEquiv Δ κ' hi').symm ⟨u.1.val,hMem⟩) =
          orderedCutEquiv Δ κ' hi' j.1
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext (hK.trans hU).symm
      · exact finTwoEquiv.symm_apply_eq.mpr hSign.symm
    change α' (sideVertex Δ κ' hi' hs' hd' j) = α' v
    unfold sideVertex
    rw [←hOrdered,Equiv.symm_apply_apply]
    exact congrArg α' hq

#print axioms nativeMarkedShoreSlotEquiv_seam
#print axioms original_exterior_marked_slot_reads_new_incidence

end WP.V5.BoundaryRelabelProposal
