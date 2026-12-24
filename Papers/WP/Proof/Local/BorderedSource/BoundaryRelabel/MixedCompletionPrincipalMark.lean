import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MixedCompletionPrincipalGenus
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MixedCompletionPrincipalSlots
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OrderedNativeMixedMarking

/-! Mark the actual principal mixed chamber after cutting off the
auxiliary pants, with its prescribed original cusp/waist order. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000

open Set Function WP.External
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.CoreMarking WP.V5.ActualCutFibre
open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

variable {a k r : ℕ} (D : MulticurveCutData (a+k) r)
variable (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (κ : Fin (r+k) → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (β : Fin (a+(k+k)) ≃ ParabolicCuspClass l.group)
local notation "C" => mixedChamberCofiniteCompletion D
local notation "M" => cutData l.group κ hi hs hd hf β
local notation "I" => mixedCompletionKeepWaists r k
local notation "κc" => κ ∘ I
local notation "hic" => hi.comp (I).injective
local notation "hsc" => fun i => hs (I i)
local notation "hdc" => fun i j h => hd (I i) (I j) ((I).injective.ne h)
local notation "parent" => nativeOrderedParentLabel l.group κ hi hs hd hf β I
local notation "Fc" => orderedCut l.group (κ ∘ I)
local notation "α" => componentEquiv l.group κc hic hsc hdc hf β

/-- The original ordered mixed reference marks the exact retained
component, at precisely its original length tuple. -/
theorem native_mixed_completion_principal_mark
    (hConn : D.ConnectedWithin Finset.univ) (E : (C).Isomorphism M) (root : Fin D.components)
    {g : ℕ} (hg : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components)
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val (a+k)) (pants : ReferencePants R P g)
    (L : Fin k → ℝ) (hL : ∀ i, Classes.length l.group (κ (Fin.natAdd r i)) = L i) :
    let c := parent (E.vertexEquiv (Fin.castAdd k root))
    let z := GlobalFactory.lift l.group Fc ((α).symm c)
    let Q := orderedNativeMixedCusps Γ l κc hic hsc hdc hf β c
      (principalMixedCompletionCuspEquiv D l.group κ hi hs hd hf β hConn E root)
    let B := orderedNativeMixedBoundary Γ l κc hic hsc hdc hf β c
      (principalMixedCompletionWaistEquiv D l.group κ hi hs hd hf β hConn E root)
    ∃ (m : CoreMarking R (cutSurface Γ.val l Fc z) P Q B)
      (rho : BorderedWP.MarkedRepresentation P (Fin.append (fun _ : Fin a => 0) L)),
      rho.val = m.representation ∧ BorderedWP.markedImage rho = cutSurface Γ.val l Fc z := by
  let c := parent (E.vertexEquiv (Fin.castAdd k root))
  let e := principalMixedCompletionCuspEquiv D l.group κ hi hs hd hf β hConn E root
  let f := principalMixedCompletionWaistEquiv D l.group κ hi hs hd hf β hConn E root
  have hGenus := native_mixed_completion_principal_genus D l.group κ hi hs hd hf β hConn E root hg
  obtain ⟨m,rho,hRep,hImage⟩ := ordered_native_mixed_chamber_marked_point Γ l κc hic hsc hdc
    hf β c e f R P pants hGenus
  have hEq : (fun j : Fin k => Classes.length l.group ((κc) (f j).val.1)) = L :=
    funext hL
  let ρ : BorderedWP.MarkedRepresentation P (Fin.append (fun _ : Fin a => 0) L) :=
    ⟨rho.val,hEq ▸ rho.property⟩
  exact ⟨m,ρ,hRep,hImage⟩

#print axioms native_mixed_completion_principal_mark

end WP.V5.BoundaryRelabelProposal
