import Papers.WP.Proof.Geometry.ActualOrderedCoarseGenus
import Papers.WP.Proof.Geometry.ActualCutFillingNonsimple.NestedCuts
import Papers.WP.Proof.Local.DisjointCarriers.MarkedCutFactoryTransport

/-! The very same deck element that brings a fine chamber into the
selected coarse lift transports its domain and its entire return group. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Representation WP.V5.ActualCutFibre
open WP.V5.Local.CosetUnfolding WP.V5.Stage1.DisjointCarriers
open WP.V5.CutFillingNonsimple
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.GlobalFactory FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r k : ℕ}
  (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass l.group)
  (I : Fin k ↪ Fin r)

local notation "F" => orderedCut l.group κ
local notation "C" => orderedCut l.group (κ ∘ I)
local notation "η" => componentEquiv l.group (κ ∘ I) (hi.comp I.injective)
  (fun i => hs (I i)) (fun i j h => hd (I i) (I j) (I.injective.ne h)) hf β
local notation "α" => componentEquiv l.group κ hi hs hd hf β
local notation "parent" => nativeOrderedParentLabel l.group κ hi hs hd hf β I

omit [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] in
private theorem ordered_cut_subset_waists : C ⊆ F := by
  classical
  intro a ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  exact Finset.mem_image.mpr ⟨I i,Finset.mem_univ _,rfl⟩

/-- Passing to the parent cut of a selected actual point is exactly the
canonical ordered parent used by the real incidence theorem. -/
theorem native_ordered_parent_factory_point (z : ℍ) (hz : z ∈ cutOpen l.group F) :
    ∃ hc : z ∈ cutOpen l.group C,
      parent (α (factoryVertex l.group F z hz)) = η (factoryVertex l.group C z hc) := by
  let hCF := ordered_cut_subset_waists Γ l κ I
  have hZ : z ∈ cutOpen l.group C := cutOpen_antitone l.group hCF hz
  refine ⟨hZ,?_⟩
  change η (nativeCoarsenVertex l.group F C _ ((α).symm (α (factoryVertex l.group F z hz)))) = _
  rw [Equiv.symm_apply_apply]
  exact congrArg η (nativeCoarsenVertex_of_point l.group F C hCF _)

/-- Every fine return group sits, after its actual deck transport, in the
very same coarse return group, together with its closed physical domain. -/
theorem native_ordered_nested_chamber_transport (z : ℍ) (hz : z ∈ cutOpen l.group F) :
    let c := parent (α (factoryVertex l.group F z hz))
    let w := GlobalFactory.lift l.group C ((η).symm c)
    ∃ d : Deck Γ,
      (fun p : ℍ => (d : PSL2) • p) '' pieceDomain l.group F z ⊆ pieceDomain l.group C w ∧
      (Deck (cutSurface Γ l F z)).map (MulAut.conj (d : PSL2)).toMonoidHom ≤ Deck (cutSurface Γ l C w) := by
  intro c w
  obtain ⟨hc,hParent⟩ := native_ordered_parent_factory_point Γ l κ hi hs hd hf β I z hz
  have hw : w = GlobalFactory.lift l.group C (factoryVertex l.group C z hc) := by
    dsimp only [w,c]
    rw [hParent,Equiv.symm_apply_apply]
  let d := l.equivalence (factoryTransporter l.group C z hc)
  obtain ⟨hDom,hGroup⟩ := original_factory_domain_and_group Γ l C z hc
  rw [← hw] at hDom hGroup
  let hCF := ordered_cut_subset_waists Γ l κ I
  have hMon : Deck (cutSurface Γ l F z) ≤ Deck (cutSurface Γ l C z) := by
    change subgroupPSL Γ (cutStabilizer Γ l F z) ≤ subgroupPSL Γ (cutStabilizer Γ l C z)
    unfold subgroupPSL cutStabilizer
    exact Subgroup.map_mono (Subgroup.map_mono (actual_stabilizer_mono l.group hCF z hz))
  refine ⟨d,?_,?_⟩
  · rw [← hDom]
    exact image_mono (actual_domain_mono l.group hCF z)
  · rw [← hGroup]
    exact Subgroup.map_mono hMon

#print axioms native_ordered_parent_factory_point
#print axioms native_ordered_nested_chamber_transport

end WP.V5.BoundaryRelabelProposal
