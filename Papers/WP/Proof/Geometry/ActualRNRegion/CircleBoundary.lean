import Papers.WP.Proof.Geometry.ActualRNRegion.BoundaryHomeomorph

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.RNRegion
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ δ ∈ s, ¬SimpleTrace B δ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
variable (D : NeighborhoodData N)
local notation "CY" => WP.Topology.FiniteCyclicInterval.classics

/-- A finite disjoint coproduct of ACTUAL once circles parametrizes the
whole native RN frontier, using every original boundary cycle. -/
def cycleBoundaryHomeomorph
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    (D.rotation.BoundaryCycle N × LoopCircle) ≃ₜ
      {p : nativeRegion B hc l s z hz N hN hNon D hD //
        p.val ∈ frontier (nativeRegion B hc l s z hz N hN hNon D hD)} := by
  let E := nativeBoundaryHomeomorph B hc l s z hz N hN hNon D hD
  let f := fun p : D.rotation.BoundaryCycle N × LoopCircle =>
    E (cycleCircleMap N D.rotation CY p.1 p.2)
  have hcont : Continuous f := continuous_prod_of_discrete_left.mpr
    (fun c => E.continuous.comp (cycleCircleMap N D.rotation CY c).continuous)
  have hinj : Function.Injective f := by
    rintro ⟨c, a⟩ ⟨d, b⟩ he
    have hw := E.injective he
    have hcd := congrArg (boundaryWalkCycle N D.rotation) hw
    simp only [boundaryWalkCycle_cycleCircleMap] at hcd
    subst d
    exact Prod.ext rfl (cycleCircleMap_injective N D.rotation CY c hw)
  have hsurj : Function.Surjective f := by
    intro q
    let p := E.symm q
    let c := boundaryWalkCycle N D.rotation p
    have hp : p ∈ Set.range (cycleCircleMap N D.rotation CY c) := by
      rw [cycleCircleMap_range]
      rfl
    obtain ⟨a, ha⟩ := hp
    refine ⟨(c, a), ?_⟩
    change E (cycleCircleMap N D.rotation CY c a) = q
    rw [ha]
    exact E.apply_symm_apply q
  exact (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hcont hcont.isClosedMap

/-- Flatten the region subtype only after proving its actual physical
frontier lies in the closed region. -/
def nativeFrontierFlatten
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    {p : nativeRegion B hc l s z hz N hN hNon D hD //
      p.val ∈ frontier (nativeRegion B hc l s z hz N hN hNon D hD)} ≃ₜ
      frontier (nativeRegion B hc l s z hz N hN hNon D hD) where
  toFun p := ⟨p.val.val, p.property⟩
  invFun p := ⟨⟨p.val, (frontier_subset_closure.trans_eq
    (nativeRegion_compact B hc l s z hz N hN hNon D hD).isClosed.closure_eq) p.property⟩, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Complete finite-circle frontier dictionary in exactly the generic
subsurface candidate's format. It is genuinely constructed, not a count
or an arbitrary selected family of boundary loops. -/
def finiteCircleFrontierHomeomorph
    (hD : D.region ⊆ (Q).point '' intrinsicInterior (Q).model) :
    (Fin (Fintype.card (D.rotation.BoundaryCycle N)) × LoopCircle) ≃ₜ
      frontier (nativeRegion B hc l s z hz N hN hNon D hD) :=
  (((Fintype.equivFin (D.rotation.BoundaryCycle N)).symm.toHomeomorphOfDiscrete).prodCongr
    (Homeomorph.refl LoopCircle)).trans
    ((cycleBoundaryHomeomorph B hc l s z hz N hN hNon D hD).trans
      (nativeFrontierFlatten B hc l s z hz N hN hNon D hD))

end WP.V5.Stage1.RNRegion
