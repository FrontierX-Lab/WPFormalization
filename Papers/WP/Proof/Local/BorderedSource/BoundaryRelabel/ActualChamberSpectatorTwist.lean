import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffTreeReadout
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberTwistRestriction

/-! A retained original chamber on a side of a physical cut may lie
in an arbitrary deck translate of one of its two selected adjacent sides. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.BorderedSource WP.V5.Local.Statements

/-- The group preserving a connected original subregion away from the
cuff belongs to a conjugate of one actual based component stabilizer. -/
theorem chamber_deck_in_conjugate_actual_cuff_side
    {R S : CofiniteSurfaceGroup} (a : PSLAxis R.val) (D : CutSides a)
    (hSimple : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (J : Deck S.val →* Deck R.val)
    (U : Set ℍ) (hU : IsPreconnected U) (hNon : U.Nonempty) (hAway : U ⊆ cutComplement a)
    (hInv : ∀ d : Deck S.val, ∀ z ∈ U, (J d : PSL2) • z ∈ U) :
    ∃ c : Deck R.val,
      (∀ d, c⁻¹*J d*c ∈ componentStabilizer a D.left) ∨
      (∀ d, c⁻¹*J d*c ∈ componentStabilizer a D.right) := by
  let cut : Fin 1 → PSLAxis R.val := fun _ => a
  let H := actualSingleCutComponentEquiv R.val a
  have hUcut : U ⊆ CutTree.cutOpen R.val cut := by
    exact (singleton_physical_cutOpen R.val a).symm ▸ hAway
  obtain ⟨w,hw⟩ := hNon
  let w₀ : CutTree.CutPoint R.val cut := ⟨w,hUcut hw⟩
  let W : CutTree.Vertex R.val cut := ConnectedComponents.mk w₀
  have hRegion : CutTree.componentRegion R.val cut W = connectedComponentIn (CutTree.cutOpen R.val cut) w :=
    CutTree.componentRegion_eq_componentIn R.val cut W w₀ rfl
  have hSmall : U ⊆ CutTree.componentRegion R.val cut W := by
    rw [hRegion]
    exact hU.subset_connectedComponentIn hw hUcut
  have hFixed (d : Deck S.val) : J d • W = W := by
    have hp : (J d : PSL2) • w ∈ CutTree.componentRegion R.val cut (J d • W) := by
      change (J d : PSL2) • w ∈ CutTree.componentRegion R.val cut
        (CutTree.componentAction R.val cut (J d) W)
      rw [CutTree.componentRegion_move]
      exact mem_image_of_mem _ (hSmall hw)
    have hq : (J d : PSL2) • w ∈ CutTree.componentRegion R.val cut W := hSmall (hInv d w hw)
    exact hp.2.symm.trans hq.2
  obtain ⟨_,_,_,_,hOrbits,_,_⟩ := actual_single_cuff_tree_readout R.val a D hSimple
  rcases hOrbits W with ⟨c,hc⟩ | ⟨c,hc⟩
  · refine ⟨c,Or.inl (fun d => ?_)⟩
    rw [←actualSingleCutComponentEquiv_stabilizer R.val a D.left]
    change (c⁻¹*J d*c) • (H D.left) = H D.left
    rw [mul_smul,mul_smul,hc,hFixed,←hc,inv_smul_smul]
  · refine ⟨c,Or.inr (fun d => ?_)⟩
    rw [←actualSingleCutComponentEquiv_stabilizer R.val a D.right]
    change (c⁻¹*J d*c) • (H D.right) = H D.right
    rw [mul_smul,mul_smul,hc,hFixed,←hc,inv_smul_smul]

/-- A true spectator twist leaves the original restricted chamber
marked point fixed even with its literal independently based lift. -/
theorem original_marked_chamber_spectator_twist_conjugate_of_containment
    {R S : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (D : ReferencePants R P g) (i : Fin (pantsDimension g n))
    (J : Deck S.val →* Deck R.val) (U : Set ℍ)
    (hU : IsPreconnected U) (hNon : U.Nonempty) (hAway : U ⊆ cutComplement (D.axis i))
    (hInv : ∀ d : Deck S.val, ∀ z ∈ U, (J d : PSL2) • z ∈ U)
    (rho tau : BorderedWP.MarkedRepresentation P L) (t : ℝ)
    (hTw : BorderedWP.PhysicalTwistRelation D i rho tau t) :
    RepresentationConjugate (restrictMarkedHolonomy J rho.val) (restrictMarkedHolonomy J tau.val) := by
  obtain ⟨c,hc⟩ := chamber_deck_in_conjugate_actual_cuff_side (D.axis i) (D.sides i)
    (D.simple i) J U hU hNon hAway hInv
  let J' := (MulAut.conj c⁻¹).toMonoidHom.comp J
  have hJ (d : Deck S.val) : J' d = c⁻¹*J d*c := by
    simp only [J',MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv]
  have hSide :
      (∀ d, J' d ∈ componentStabilizer (D.axis i) (D.sides i).left) ∨
      (∀ d, J' d ∈ componentStabilizer (D.axis i) (D.sides i).right) := by
    simpa only [hJ] using hc
  obtain ⟨b,hB⟩ := original_marked_chamber_spectator_twist_conjugate D i J' rho tau t hTw hSide
  refine ⟨rho.val.hom c*b*(tau.val.hom c)⁻¹,fun d => ?_⟩
  change tau.val.hom (J d) =
    (rho.val.hom c*b*(tau.val.hom c)⁻¹)⁻¹ * rho.val.hom (J d) *
      (rho.val.hom c*b*(tau.val.hom c)⁻¹)
  have he := hB d
  change tau.val.hom (J' d) = b⁻¹*rho.val.hom (J' d)*b at he
  rw [hJ,map_mul,map_mul,map_inv,map_mul,map_mul,map_inv] at he
  calc
    _ = tau.val.hom c*((tau.val.hom c)⁻¹*tau.val.hom (J d)*tau.val.hom c)*(tau.val.hom c)⁻¹ := by group
    _ = _ := by rw [he]; group

#print axioms chamber_deck_in_conjugate_actual_cuff_side
#print axioms original_marked_chamber_spectator_twist_conjugate_of_containment

end WP.V5.BoundaryRelabelProposal
