import Papers.WP.Proof.Local.GenuineCutModuli.OriginalRegluedNativePSLMarking
import Papers.WP.Proof.Local.ActualNativeCutFibre.Effective
import Papers.WP.Proof.Local.CutNielsen.Scope

/-! The chosen native coarse chamber is the very same physical region and
surface subgroup as its original ordered PSL chamber. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutNielsen
open WP.V5.Local.CutTree WP.V5.Local.CosetUnfolding WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.DisjointCarriers WP.V5.ActualCutFibre WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.GlobalFactory FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (P : PeripheralSystem R.val n) (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ e, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group (κ e)).axis) (Ico 0 (Classes.length l.group (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)

local notation "Γ" => R.val
local notation "a" => nativeReferencePSLAxis Γ l ∘ κ
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "z" c:max => FiniteCut.GlobalFactory.lift l.group F ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "V" c:max => originalNativeRegluingChamber R l P κ hi hs hd hf c

/-- The literal native open chamber and its marked PSL region coincide. -/
theorem original_native_regluing_chamber_region (c : Fin (D).components) :
    componentRegion Γ a (V c) = FiniteCut.cutComponent l.group F (z c) := by
  have hOpen := prescribedNativeTuple_cutOpen Γ l a
  rw [prescribedNativeTuple_nativeReferencePSLAxis Γ l κ] at hOpen
  have hZ : z c ∈ CutTree.cutOpen Γ a := hOpen ▸ lift_mem l.group F _
  rw [componentRegion_eq_componentIn Γ a (V c) ⟨z c,hZ⟩ rfl]
  unfold FiniteCut.cutComponent
  rw [hOpen]

/-- In particular the two notions of child deck group define the same
subgroup surface in the ambient coordinate, not just isomorphic groups. -/
theorem original_native_regluing_chamber_surface (c : Fin (D).components) :
    cutSurface Γ l F (z c) = componentSurface Γ a (V c) := by
  apply congrArg (subgroupSurface Γ)
  ext d
  obtain ⟨b,rfl⟩ := l.equivalence.surjective d
  rw [cutStabilizer_mem,mem_componentStabilizer_iff_region,original_native_regluing_chamber_region R l P κ hi hs hd hf c]
  change ((fun x : ℍ => (b : SL(2,ℝ)) • x) '' FiniteCut.cutComponent l.group F (z c) = _) ↔ _
  have hAction (x : ℍ) : (b : SL(2,ℝ)) • x = (l.equivalence b : PSL2) • x :=
    (lift_action Γ l b x).symm
  simp only [hAction]

end WP.V5.GenuineChildCut
