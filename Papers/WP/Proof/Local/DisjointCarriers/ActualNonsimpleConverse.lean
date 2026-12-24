import Papers.WP.Proof.Local.DisjointCarriers.ActualNonsimple
import Papers.WP.Proof.Local.ActualCutFillingPrimitive.Orbital

/-! If a realized actual cut has two filled marked children, their
original ambient primitive geodesics recover both physical carriers. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uB vB
open Set
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Stage1.DisjointCarriers
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.PrimitiveNetwork WP.V5.Stage1.OriginalMarkedCut
open WP.V5.CutComponentFamily WP.V5.CutFillingPrimitive
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps

variable {Psi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Psi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hcA : CompleteAmbient A} {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB)
  (B : BorderedGeometry.{uB,vB}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface))

local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l

variable {n k : ℕ} (beta : Fin n ≃ ParabolicCuspClass l.group)
  (kappa : Fin k → Classes.Primitive l.group) (hi : Function.Injective kappa)
  (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
    (Ico 0 (Classes.length l.group (kappa i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))

local notation "D" => cutData B hc l kappa hi hs hd beta
local notation "Q" c:max => pieceAt B hc l kappa hi hs hd beta c

include W0 h in
private theorem actual_filled_child_recovers_nonsimple_carrier (c : Fin (D).components)
    (α : (Q c).model.curves.Primitive) (hFill : FullFilling (Q c).model (Q c).boundary α) :
    let γ := (Q c).primitiveProjection α
    ∃ hγ : ¬ SimpleTrace B γ,
      (nonsimpleCarrierImage B hc l γ hγ).val = (Q c).point '' intrinsicInterior (Q c).model := by
  let F := MarkedCut.orderedCut l.group kappa
  let z := componentPoint B hc l kappa hi hs hd beta c
  have hz : z ∈ cutOpen l.group F := GlobalFactory.lift_mem l.group F _
  have hTarget := sourcePiece_fullFilling_iff_minimum B hc l F
    (MarkedCut.orderedCut_simple l.group kappa hs)
    (MarkedCut.orderedCut_disjoint l.group kappa hd) z hz W0 h α
  obtain ⟨hNS,hMin⟩ := hTarget.mp hFill
  let γ := (Q c).primitiveProjection α
  let S := actualNonsimpleSupport B hc l γ hNS
  refine ⟨hNS,?_⟩
  apply Set.Subset.antisymm
  · apply S.minimal (Q c) (pieceAt_region B hc l kappa hi hs hd beta c)
      (pieceAt_boundaryData B hc l kappa hi hs hd beta c)
    intro δ hδ
    have hEq : δ = γ := Finset.mem_singleton.mp hδ
    subst δ
    exact hMin.1
  · exact hMin.2 S.piece S.region S.boundary (S.contains γ (Finset.mem_singleton_self γ))

include W0 h in
/-- On every original realized finite cut, two full-filling children give
back their exact minimal carriers, with disjoint physical interiors. The
ordinary finite-type source is the same one used by the single-child
filling theorem. -/
theorem actual_joint_cut_filled_children_recover_carriers
    (c d : Fin (D).components) (hcd : c ≠ d)
    (α : (Q c).model.curves.Primitive) (β : (Q d).model.curves.Primitive)
    (hα : FullFilling (Q c).model (Q c).boundary α)
    (hβ : FullFilling (Q d).model (Q d).boundary β) :
    let γ := (Q c).primitiveProjection α
    let δ := (Q d).primitiveProjection β
    ∃ (hγ : ¬ SimpleTrace B γ) (hδ : ¬ SimpleTrace B δ),
      (nonsimpleCarrierImage B hc l γ hγ).val = (Q c).point '' intrinsicInterior (Q c).model ∧
      (nonsimpleCarrierImage B hc l δ hδ).val = (Q d).point '' intrinsicInterior (Q d).model ∧
      Disjoint (B.curves.trace γ) (B.curves.trace δ) := by
  obtain ⟨hγ,hY⟩ := actual_filled_child_recovers_nonsimple_carrier W0 B hc h l beta kappa hi hs hd c α hα
  obtain ⟨hδ,hZ⟩ := actual_filled_child_recovers_nonsimple_carrier W0 B hc h l beta kappa hi hs hd d β hβ
  let γ := (Q c).primitiveProjection α
  let δ := (Q d).primitiveProjection β
  refine ⟨hγ,hδ,hY,hZ,?_⟩
  have hD : Disjoint ((Q c).point '' intrinsicInterior (Q c).model)
      ((Q d).point '' intrinsicInterior (Q d).model) := by
    rw [pieceAt_image,pieceAt_image]
    apply Set.disjoint_left.mpr
    rintro p ⟨hp,hC⟩ ⟨hp',hE⟩
    exact hcd (hC.symm.trans hE)
  apply hD.mono
  · rw [← hY]
    exact (actualNonsimpleSupport B hc l γ hγ).contains γ (Finset.mem_singleton_self γ)
  · rw [← hZ]
    exact (actualNonsimpleSupport B hc l δ hδ).contains δ (Finset.mem_singleton_self δ)

end WP.V5.Stage1.DisjointCarriers
