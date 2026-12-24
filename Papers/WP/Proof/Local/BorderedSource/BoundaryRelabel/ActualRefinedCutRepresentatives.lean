import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeReferenceAxes
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeMarkedChamberComparison
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedNativeChambers

/-! Choose the original PSL lifts of the actual native refined chambers,
with their literal core interiors, subgroup and distinct downstairs labels. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutNielsen WP.V5.Local.CutTree WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.ActualCutFibre
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

variable (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {n r : ℕ} (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
    (Ico 0 (Classes.length l.group (κ e))))
  (hd : ∀ e j, e ≠ j → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass l.group)

local notation "D" => cutData l.group κ hi hs hd hf β
local notation "K" => orderedCut l.group κ
local notation "cut" => (nativeReferencePSLAxis Γ.val l ∘ κ)
local notation "a[" c "]" => (componentEquiv l.group κ hi hs hd hf β).symm c
local notation "z[" c "]" => GlobalFactory.lift l.group K a[c]

/-- Select the exact upstairs chamber containing the original
representative point of a given marked native refined piece. -/
def originalRefinedCutRepresentative (c : Fin (D).components) : Vertex Γ.val cut := by
  have hK := prescribedNativeTuple_cutOpen Γ.val l cut
  rw [prescribedNativeTuple_nativeReferencePSLAxis Γ.val l κ] at hK
  exact ConnectedComponents.mk (⟨z[c],hK ▸ GlobalFactory.lift_mem l.group K a[c]⟩ : CutPoint Γ.val cut)

local notation "C" => originalRefinedCutRepresentative Γ l κ hi hs hd hf β

private theorem refined_cut_representative_point (c : Fin (D).components) :
    z[c] ∈ componentRegion Γ.val cut (C c) := by
  unfold originalRefinedCutRepresentative
  exact ⟨_,rfl⟩

theorem original_refined_cut_chamber_region (c : Fin (D).components) :
    cutComponent l.group K z[c] = componentRegion Γ.val cut (C c) := by
  have h := prescribedNativeTuple_chamber_eq Γ.val l cut (C c)
    (refined_cut_representative_point Γ l κ hi hs hd hf β c)
  rwa [prescribedNativeTuple_nativeReferencePSLAxis Γ.val l κ] at h

theorem original_refined_cut_chamber_group (c : Fin (D).components) :
    Deck (cutSurface Γ.val l K z[c]) = Deck (componentSurface Γ.val cut (C c)) := by
  have h := prescribedNativeTuple_cutSurface_group Γ.val l cut (C c)
    (refined_cut_representative_point Γ l κ hi hs hd hf β c)
  rwa [prescribedNativeTuple_nativeReferencePSLAxis Γ.val l κ] at h

private theorem originalFactoryVertex_cast_lift
    {F₀ F₁ : Finset (Classes.Primitive l.group)} (h : F₀ = F₁)
    (v : Components l.group F₀) (hz : GlobalFactory.lift l.group F₀ v ∈ FiniteCut.cutOpen l.group F₁) :
    factoryVertex l.group F₁ (GlobalFactory.lift l.group F₀ v) hz =
      Equiv.cast (congrArg (Components l.group) h) v := by
  subst F₁
  change factoryVertex l.group F₀ (GlobalFactory.lift l.group F₀ v) hz = v
  apply (componentImage_iff l.group F₀ v _).mp
  exact ⟨_,mem_cutComponent l.group F₀ _ hz,rfl⟩

theorem original_refined_cut_chamber_labels :
    Injective (downstairsComponent Γ.val cut ∘ C) := by
  let K' := orderedCut l.group (prescribedNativeTuple Γ.val l cut)
  have hU : K = K' := congrArg (orderedCut l.group) (prescribedNativeTuple_nativeReferencePSLAxis Γ.val l κ).symm
  let E := Equiv.cast (congrArg (Components l.group) hU)
  let V := originalNativeCutDownstairsVertexEquiv Γ.val l cut
  have h (c : Fin (D).components) : downstairsComponent Γ.val cut (C c) = V (E a[c]) := by
    have hz := refined_cut_representative_point Γ l κ hi hs hd hf β c
    have hEq := originalNativeCutDownstairsVertexEquiv_factoryVertex Γ.val l cut (C c) z[c] hz
    change V (factoryVertex l.group K' z[c] _) = _ at hEq
    rw [originalFactoryVertex_cast_lift Γ l hU a[c] _] at hEq
    exact hEq.symm
  intro a b hab
  exact (componentEquiv l.group κ hi hs hd hf β).symm.injective
    (E.injective (V.injective ((h a).symm.trans (hab.trans (h b)))))

#print axioms original_refined_cut_chamber_region
#print axioms original_refined_cut_chamber_group
#print axioms original_refined_cut_chamber_labels

end WP.V5.BoundaryRelabelProposal
