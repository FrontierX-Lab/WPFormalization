import Papers.WP.Proof.Local.DisjointCarriers.PrescribedNativeTuple
import Papers.WP.Proof.Local.ActualNativeCutFibre.Effective
import Papers.WP.Proof.Local.CutNielsen.Scope

/-! The same original chambers and their actual mother-surface
stabilizers persist on the coherent SL lift used by the WP cut code. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding WP.V5.ActualCutFibre
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {m : ℕ} (cut : Fin m → PSLAxis Γ)

local notation "K" => FiniteCut.MarkedCut.orderedCut l.group (prescribedNativeTuple Γ l cut)

/-- The preferred raw cut and the effective cut give the same complete
open subset of the original plane for every actual chamber. -/
theorem prescribedNativeTuple_chamber_eq (c : Vertex Γ cut) {z : ℍ}
    (hz : z ∈ componentRegion Γ cut c) :
    FiniteCut.cutComponent l.group K z = componentRegion Γ cut c := by
  change connectedComponentIn (FiniteCut.cutOpen l.group K) z = _
  rw [prescribedNativeTuple_cutOpen,connectedComponentIn_eq_image hz.1]
  ext y
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w.property,(ConnectedComponents.coe_eq_coe'.mpr hw).trans hz.2⟩
  · rintro ⟨hy,hyc⟩
    exact ⟨⟨y,hy⟩,ConnectedComponents.coe_eq_coe'.mp (hyc.trans hz.2.symm),rfl⟩

/-- The actual effective group of the lifted cut and the PSL component
stabilizer are the same matrix subgroup, without a separate marking. -/
theorem prescribedNativeTuple_cutSurface_group (c : Vertex Γ cut) {z : ℍ}
    (hz : z ∈ componentRegion Γ cut c) :
    Deck (cutSurface Γ l K z) = Deck (componentSurface Γ cut c) := by
  have hU := prescribedNativeTuple_chamber_eq Γ l cut c hz
  have hEq : cutStabilizer Γ l K z = componentStabilizer Γ cut c := by
    ext d
    let b := l.equivalence.symm d
    have hb : l.equivalence b = d := l.equivalence.apply_symm_apply d
    rw [← hb,cutStabilizer_mem,mem_componentStabilizer_iff_region]
    change ((fun w : ℍ => b • w) '' FiniteCut.cutComponent l.group K z =
      FiniteCut.cutComponent l.group K z) ↔
      (fun w : ℍ => (l.equivalence b : PSL2) • w) '' componentRegion Γ cut c =
      componentRegion Γ cut c
    have hAct : (fun w : ℍ => b • w) =
        fun w : ℍ => (l.equivalence b : PSL2) • w := by
      funext w
      exact (WP.V5.Stage1.CoherentLift.lift_action (Deck Γ) l b w).symm
    rw [hU,hAct]
  change subgroupPSL Γ (cutStabilizer Γ l K z) = subgroupPSL Γ (componentStabilizer Γ cut c)
  rw [hEq]

end WP.V5.Stage1.DisjointCarriers
