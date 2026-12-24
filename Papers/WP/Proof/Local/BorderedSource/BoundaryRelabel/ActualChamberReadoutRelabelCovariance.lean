import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualChamberCoreMarkingRelabel
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualChamberJointPointReadout
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalChamberSpectatorLengths

/-! The original measurable local waist change is exactly the point
readout from the same chamber with the other original cuff marking. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Function Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Local.Statements WP.V5.ReindexedCut

variable {R S : CofiniteSurfaceGroup} {Γ : SurfaceGroup} {a k n m : ℕ}
  {P : PeripheralSystem S.val m} {Q : PeripheralSystem Γ a} {B : BoundarySystem Γ k}
  {P₀ : PeripheralSystem R.val n} {L : Fin n → ℝ} {σ : Equiv.Perm (Fin m)}
  (e : Fin (a+k) ≃ Fin m) (M : CoreMarking S Γ (reindexPeripheral P e) Q B)
  (hSub : Deck Γ ≤ Deck R.val) (r : PeripheralRelabelling P σ)

local notation "E" => (e.trans σ.symm)
local notation "localRelabel" => original_chamber_marking_precompose_cuff_relabel e M r

/-- Both local markings read the same original ambient peripheral word
up to signed conjugation at each physical end. -/
theorem original_chamber_precomposed_peripheral_words (j : Fin (a+k)) :
    pslConjugateOrInverse
      (markedChamberDeckEmbedding (R := R) M hSub ((reindexPeripheral P e).generator j))
      (markedChamberDeckEmbedding (R := R) (localRelabel) hSub ((reindexPeripheral P E).generator j)) := by
  have h := r.peripheral (σ.symm (e j))
  rw [σ.apply_symm_apply] at h
  exact pslConjugate_inclusion hSub (pslConjugateOrInverse_map M.equivalence h)

/-- The physical external vector is the same in the native end index
order after the same change of local cuff marking. -/
theorem original_chamber_precomposed_outer_lengths
    (rho : BorderedWP.MarkedRepresentation P₀ L) (label : Fin a → Fin n) :
    actualMarkedChamberLengths (localRelabel) hSub rho label = actualMarkedChamberLengths M hSub rho label := by
  funext j
  induction j using Fin.addCases with
  | left j => simp only [actualMarkedChamberLengths,Fin.append_left]
  | right j =>
    simp only [actualMarkedChamberLengths,Fin.append_right]
    exact markedPhysicalLength_eq_of_signed_conjugate rho.val
      (original_chamber_precomposed_peripheral_words e M hSub r (Fin.natAdd a j))

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}

/-- Reading the ambient point with the precomposed local marking gives
exactly the original four-ended chart transition on its measured fibre. -/
theorem actualFourEndedChamberPointRead_precompose_local_marking
    (J : ClassicalBorderedSlices W) (hs : Stable 0 4)
    (e : Fin (a+k) ≃ Fin 4) (M : CoreMarking (W.typeData 0 4 hs).reference Γ
      (reindexPeripheral (W.typeData 0 4 hs).referencePeripheral e) Q B)
    (hSub : Deck Γ ≤ Deck R.val) (hNonempty : (interior (coreDomain (Deck Γ))).Nonempty)
    {σ₀ : Equiv.Perm (Fin 4)} (r : PeripheralRelabelling (W.typeData 0 4 hs).referencePeripheral σ₀)
    {Z : Set (Fin n)} (label : Fin a → Fin n)
    (hLabel : ∀ j, pslConjugateOrInverse (P₀.generator (label j))
      (markedChamberDeckEmbedding (R := R) M hSub
        ((reindexPeripheral (W.typeData 0 4 hs).referencePeripheral e).generator (Fin.castAdd k j))))
    (L : LengthFace n Z) (rho : BorderedWP.MarkedRepresentation P₀ L.val)
    (L₁ : LengthFace 4 (e.symm ⁻¹' chamberLengthFaceZeros (k := k) Z label))
    (hL : L₁.val = actualMarkedChamberLengths M hSub rho label ∘ e.symm)
    (tau : BorderedWP.MarkedRepresentation (W.typeData 0 4 hs).referencePeripheral L₁.val)
    (hTau : tau.val = restrictMarkedHolonomy (markedChamberDeckEmbedding M hSub) rho.val) :
    let e' := e.trans σ₀.symm
    let M' := original_chamber_marking_precompose_cuff_relabel e M r
    let point := BorderedWP.toMarkedClass rho
    let hLabel' (j : Fin a) := pslConjugate_trans (hLabel j)
      (original_chamber_precomposed_peripheral_words e M hSub r (Fin.castAdd k j))
    let q := actualFourEndedChamberPointRead J hs e M hSub hNonempty label hLabel L point
    let q' := actualFourEndedChamberPointRead J hs e' M' hSub hNonempty label hLabel' L point
    q' = (relabelLengthFace σ₀ q.1,(originalFourEndedRelativeJointChart J hs r q).2) := by
  intro e' M' point hLabel' q q'
  let P₁ := (W.typeData 0 4 hs).referencePeripheral
  let L' := relabelLengthFace σ₀ L₁
  have hL' : L'.val = actualMarkedChamberLengths M' hSub rho label ∘ e'.symm := by
    change L₁.val ∘ σ₀ = actualMarkedChamberLengths M' hSub rho label ∘ e'.symm
    rw [hL]
    change (actualMarkedChamberLengths M hSub rho label ∘ e.symm) ∘ σ₀ =
      actualMarkedChamberLengths (original_chamber_marking_precompose_cuff_relabel e M r) hSub rho label ∘ e'.symm
    rw [original_chamber_precomposed_outer_lengths e M hSub r rho label]
    rfl
  let eta : BorderedWP.MarkedRepresentation P₁ L'.val := r.move P₁ L₁.val tau
  have hEta : eta.val = restrictMarkedHolonomy (markedChamberDeckEmbedding M' hSub) rho.val := by
    change r.precompose P₁ tau.val = restrictMarkedHolonomy (markedChamberDeckEmbedding M' hSub) rho.val
    rw [hTau]
    rfl
  let C := (J.typeSource 0 4 hs).family
  have hq : q = (L₁,fourEndedWaistCoordinates ((C.coordinates L₁.val L₁.nonnegative).chart
      (BorderedWP.toMarkedClass tau))) :=
    actualFourEndedChamberPointRead_exact_marked_holonomy J hs e M hSub hNonempty label hLabel L rho L₁ hL tau hTau
  have hq' : q' = (L',fourEndedWaistCoordinates ((C.coordinates L'.val L'.nonnegative).chart
      (BorderedWP.toMarkedClass eta))) :=
    actualFourEndedChamberPointRead_exact_marked_holonomy J hs e' M' hSub hNonempty label hLabel' L rho L' hL' eta hEta
  rw [hq,hq',originalFourEndedRelativeJointChart_apply J hs r L₁ (BorderedWP.toMarkedClass tau)]
  rfl

#print axioms original_chamber_precomposed_peripheral_words
#print axioms original_chamber_precomposed_outer_lengths
#print axioms actualFourEndedChamberPointRead_precompose_local_marking

end WP.V5.BoundaryRelabelProposal
