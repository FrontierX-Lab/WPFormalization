import Papers.WP.Proof.Local.DisjointCarriers.MarkedCutSideTransport
import Papers.WP.Proof.Spectral.CriticalMatching.ReferenceCutModel.DeckBands

/-! The original ordered cut catalogue under the actual PSL conjugacy of
the complete marked samples, with independent coherent deck lifts. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ReferenceCutModel
open WP.V5.Spectral.ConjugateExponentProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory

variable (Γ Δ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (m : SL2Lift (Deck Δ))
  (T : PSL2) (hT : (Deck Γ).map (MulAut.conj T).toMonoidHom = Deck Δ)

private def frameIsometry : ℍ ≃ᵢ ℍ :=
  ⟨(Homeomorph.smul T).toEquiv,isometry_smul ℍ T⟩

/-- The same actual PSL conjugation of the ordered cut induces the
component equivalence, and it is fixed by the projection of every
actual base point of that cut. -/
def actualPSLCutComponentEquiv
    (F : Finset (Classes.Primitive l.group)) (K : Finset (Classes.Primitive m.group))
    (hOpen : (fun p : ℍ => T • p) '' cutOpen l.group F = cutOpen m.group K) :
    Components l.group F ≃ Components m.group K :=
  orderedCutComponentEquiv l.group m.group (frameIsometry T)
    (completeLiftedConjugacy Γ Δ l m T hT)
    (completeLiftedConjugacy_projection Γ Δ l m T hT) F K hOpen

theorem actualPSLCutComponentEquiv_factoryVertex
    [IsCancelSMul l.group ℍ] [IsCancelSMul m.group ℍ]
    (F : Finset (Classes.Primitive l.group)) (K : Finset (Classes.Primitive m.group))
    (hOpen : (fun p : ℍ => T • p) '' cutOpen l.group F = cutOpen m.group K)
    (z : ℍ) (hz : z ∈ cutOpen l.group F) :
    actualPSLCutComponentEquiv Γ Δ l m T hT F K hOpen (factoryVertex l.group F z hz) =
      factoryVertex m.group K (T • z) (hOpen.subset ⟨z,hz,rfl⟩) :=
  orderedCutComponentEquiv_factoryVertex l.group m.group (frameIsometry T)
    (completeLiftedConjugacy Γ Δ l m T hT)
    (completeLiftedConjugacy_projection Γ Δ l m T hT) F K hOpen z hz

/-- The edge-side labels of the two complete cuts correspond under this
very same component equivalence, with one possible flip per curve. -/
theorem actualPSLCutComponentEquiv_sideVertex
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    [DiscreteTopology m.group] [IsCancelSMul m.group ℍ]
    {r : ℕ} (κ : Fin r → Classes.Primitive l.group) (ξ : Fin r → Classes.Primitive m.group)
    (hκi : Function.Injective κ)
    (hκs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
      (Ico 0 (Classes.length l.group (κ i))))
    (hκd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
    (hξi : Function.Injective ξ)
    (hξs : ∀ i, InjOn (OrbitSurface.projection m.group ∘ (Classes.representative m.group (ξ i)).axis)
      (Ico 0 (Classes.length m.group (ξ i))))
    (hξd : ∀ i j, i ≠ j → Disjoint (Classes.trace m.group (ξ i)) (Classes.trace m.group (ξ j)))
    (hTrace : ∀ i, Classes.trace m.group (ξ i) =
      completeLiftedConjugacy Γ Δ l m T hT '' Classes.trace l.group (κ i))
    (hOpen : (fun p : ℍ => T • p) '' cutOpen l.group (orderedCut l.group κ) =
      cutOpen m.group (orderedCut m.group ξ)) :
    ∃ flip : Fin r → Bool, ∀ i j,
      actualPSLCutComponentEquiv Γ Δ l m T hT (orderedCut l.group κ) (orderedCut m.group ξ) hOpen
        (sideVertex l.group κ hκi hκs hκd (i,j)) =
          sideVertex m.group ξ hξi hξs hξd (i,if flip i then j.rev else j) := by
  let E := completeLiftedDeckEquiv Γ Δ l m T hT
  have hE (a : l.group) (z : ℍ) : E a • frameIsometry T z = frameIsometry T (a • z) := by
    have h : (m.equivalence (E a) : PSL2) = T * (l.equivalence a : PSL2) * T⁻¹ := by
      dsimp only [E, completeLiftedDeckEquiv, MulEquiv.trans_apply]
      rw [m.equivalence.apply_symm_apply, conjugateDeckEquiv_coe]
    change ((E a : m.group) : SL(2,ℝ)) • (T • z) = T • ((a : SL(2,ℝ)) • z)
    rw [← lift_action (Deck Δ) m (E a), ← lift_action (Deck Γ) l a, h, mul_smul, mul_smul,
      inv_smul_smul]
  exact orderedCutComponentEquiv_sideVertex l.group m.group E (frameIsometry T) hE
    (completeLiftedConjugacy Γ Δ l m T hT) (completeLiftedConjugacy_projection Γ Δ l m T hT)
    κ ξ hκi hκs hκd hξi hξs hξd hTrace hOpen

end WP.V5.Stage1.DisjointCarriers
