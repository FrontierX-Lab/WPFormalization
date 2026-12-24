import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeCofiniteMixedCutCore
import Papers.WP.Proof.Local.NativeCoreCoordinates.FiniteCut
import Papers.WP.Proof.Spectral.Funnel.MarkedTopology.LiteralFunnelTopology

/-! A placed original piece and the corresponding true finite-cut
closed chamber have the same core quotient, with the exact covering map. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.ActualCutFibre WP.V5.NativeCoordinates
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.V5.Spectral.QuotientConjugacyProof WP.V5.Spectral.MarkedTopologyProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut ConvexDomain

variable (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {k : ℕ} (κ : Fin k → Classes.Primitive l.group)
  (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
    (Ico 0 (Classes.length l.group (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (z : ℍ) (hz : z ∈ cutOpen l.group (orderedCut l.group κ))

local notation "F" => orderedCut l.group κ
local notation "D" => pieceGroup l.group F z
local notation "C" => pieceDomain l.group F z
local notation "Ω" => cutSurface Γ.val l F z

variable (Λ : SurfaceGroup) (q : PSL2)
  (hQ : (Deck Λ).map (MulAut.conj q).toMonoidHom = Deck (cutSurface Γ.val l (orderedCut l.group κ) z))

include hs hd hz hQ in
/-- The actually placed closed core, including every original boundary
point, is identified with the same finite-cut chamber of the sewn parent. -/
theorem native_cofinite_closed_chamber_transport :
    ∃ H : CorePoint Λ ≃ₜ Space D C,
      ∀ (p : ℍ) (hp : p ∈ CoreCover.coreDomain (Deck Λ)),
        (H ⟨projection Λ p,⟨p,hp,rfl⟩⟩).val = OrbitSurface.projection D (q • p) := by
  let hCore := native_cofinite_pieceDomain_eq_core Γ l κ hs hd z hz
  let m := withNativeGroup (Deck Ω) (cutLift Γ.val l F z) D (cutLift_group Γ.val l F z).symm
  let E : Space D C ≃ₜ CorePoint Ω :=
    (liftHomeomorph Ω m).subtype (fun p => (lift_mem_core Ω m C hCore p).symm)
  let T : CorePoint Λ ≃ₜ CorePoint Ω :=
    (conjugatePointHomeomorph Λ Ω q hQ).subtype (conjugate_mem_coreRegion Λ Ω q hQ)
  refine ⟨T.trans E.symm,fun p hp => ?_⟩
  have hp' : q • p ∈ C := by
    rw [hCore,conjugate_coreDomain Λ Ω q hQ]
    exact ⟨p,hp,rfl⟩
  let u : Space D C := ⟨OrbitSurface.projection D (q • p),⟨q • p,hp',rfl⟩⟩
  have hu : E u = T ⟨projection Λ p,⟨p,hp,rfl⟩⟩ := by
    apply Subtype.ext
    rfl
  change (E.symm (T ⟨projection Λ p,⟨p,hp,rfl⟩⟩)).val = u.val
  rw [← hu,Homeomorph.symm_apply_apply]

#print axioms native_cofinite_closed_chamber_transport

end WP.V5.BoundaryRelabelProposal
