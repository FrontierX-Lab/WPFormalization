import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalChamberMixedRestriction
import Papers.WP.Proof.Local.BorderedSource.FrickeExhaustion

/-! The actual joint source coordinates of a finite-cut chamber of
arbitrary stable type. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreMarking WP.V5.Local.CoreCover
open WP.V5.Local.CoreEnds WP.V5.ReindexedCut
open WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicCusps WP.V5.Spectral.ActualCuspCountProof

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  (F : Finset (Classes.Primitive l.group)) (z : ℍ)
  (Γ : SurfaceGroup) (m : SL2Lift (Deck Γ)) (hD : pieceGroup l.group F z = m.group)

variable [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] (hz : z ∈ cutOpen l.group F)
  {n a : ℕ} (P₀ : PeripheralSystem R.val n) (Q : PeripheralSystem Γ a)

variable (hArea : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
  (hs : ∀ c ∈ F, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (hCore : pieceDomain l.group F z = coreDomain (Deck Γ))

universe u v w
open WP WP.External WP.External.HyperbolicPacking WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CuspLabels WP.V5.CutComponentFamily

include hCore in
/-- A native reference chamber of any stable type restricts the original
marked mixed quotient to the corresponding joint child coordinates, in its
prescribed order and with exactly its physical boundary lengths. -/
theorem original_chamber_joint_coordinates_all_types
    {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {SB : SourceBundle A hc}
    {W : ClassicalWPSource SB} (J : ClassicalBorderedSlices W)
    {g₁ m₁ : ℕ} (st : Stable g₁ m₁) {k : ℕ} (B : BoundarySystem Γ k) (e : Fin (a+k) ≃ Fin m₁)
    (hg : OriginalBD.geometricGenus l.group F z hz hArea hs hd = g₁)
    (Z : Set (Fin n)) :
    let hSub := original_finite_cut_deck_inclusion R l F z Γ m hD
    let label := original_chamber_ambient_cusp_label R l F z Γ m hD hz P₀ Q
    let P := (W.typeData g₁ m₁ st).referencePeripheral
    let S := (W.typeData g₁ m₁ st).reference
    ∃ (M : CoreMarking S Γ (reindexPeripheral P e) Q B)
      (hLabel : ∀ i, pslConjugateOrInverse (P₀.generator (label i))
        (markedChamberDeckEmbedding M hSub ((reindexPeripheral P e).generator (Fin.castAdd k i))))
      (hNonempty : (interior (coreDomain (Deck Γ))).Nonempty),
      Measurable (originalChamberJointCoordinates J st e M hSub hNonempty label hLabel (Z := Z)) ∧
        ∀ (rho : TotalRepresentation P₀ Z) (i : Fin m₁),
          ((originalChamberJointCoordinates J st e M hSub hNonempty label hLabel
            (Quot.mk _ rho)).1).val i =
            actualMarkedChamberLengths M hSub
              (⟨rho.val.2,rho.property⟩ : BorderedWP.MarkedRepresentation P₀ rho.val.1.val)
              label (e.symm i) := by
  let P := (W.typeData g₁ m₁ st).referencePeripheral
  let P' := reindexPeripheral P e
  let hSub := original_finite_cut_deck_inclusion R l F z Γ m hD
  let label := original_chamber_ambient_cusp_label R l F z Γ m hD hz P₀ Q
  have hN : (interior (coreDomain (Deck Γ))).Nonempty :=
    hCore ▸ pieceDomain_interior_nonempty l.group F z hz
  obtain ⟨M,hLabel,_⟩ := original_finite_cut_chamber_restricts_to_actual_mixed_slice
    R l F z Γ m hD hz P₀ Q hArea hs hd hCore P' B
    (reindexReferencePants P e (W.typeData g₁ m₁ st).pants) hg
  exact ⟨M,hLabel,hN,measurable_originalChamberJointCoordinates J st e M hSub hN label hLabel,
    originalChamberJointCoordinates_lengths J st e M hSub hN label hLabel⟩

section UnmarkedReadout

variable {R₁ : CofiniteSurfaceGroup} {Γ₁ : SurfaceGroup} {a₁ k₁ n₁ g₁ m₁ : ℕ}
    {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}
    (st : Stable g₁ m₁) (e : Fin (a₁+k₁) ≃ Fin m₁)
    {Q₁ : PeripheralSystem Γ₁ a₁} {B₁ : BoundarySystem Γ₁ k₁}
    (M : CoreMarking (W.typeData g₁ m₁ st).reference Γ₁
      (reindexPeripheral (W.typeData g₁ m₁ st).referencePeripheral e) Q₁ B₁)
    (hSub : Deck Γ₁ ≤ Deck R₁.val) (hN : (interior (coreDomain (Deck Γ₁))).Nonempty)
    {P₁ : PeripheralSystem R₁.val n₁} {Z : Set (Fin n₁)} (label : Fin a₁ → Fin n₁)
    (hLabel : ∀ j, pslConjugateOrInverse (P₁.generator (label j))
      (markedChamberDeckEmbedding M hSub
        ((reindexPeripheral (W.typeData g₁ m₁ st).referencePeripheral e).generator (Fin.castAdd k₁ j))))

/-- The exact unmarked child point with its varying physical lengths, in the
joint slice and original label order of the given WP source. -/
def originalChamberJointModuli : TotalMarkedClass P₁ Z →
    TotalModuli (W.typeData g₁ m₁ st).referencePeripheral
      (e.symm ⁻¹' chamberLengthFaceZeros (k := k₁) Z label) :=
  totalForgetMarking _ _ ∘ unindexTotalMarkedClass (W.typeData g₁ m₁ st).referencePeripheral e ∘
    restrictChamberTotalMarkedClass M hSub hN label hLabel

theorem continuous_originalChamberJointModuli :
    Continuous (originalChamberJointModuli st e M hSub hN label hLabel (Z := Z)) :=
  (continuous_totalForgetMarking _ _).comp
    ((continuous_unindexTotalMarkedClass _ e).comp
      (continuous_restrictChamberTotalMarkedClass M hSub hN label hLabel))

/-- Over the complete original parent, exactly the transported original cusp
slots are zero in the actual child face. -/
theorem originalChamberJointZeros_complete :
    e.symm ⁻¹' chamberLengthFaceZeros (k := k₁) (univ : Set (Fin n₁)) label =
      Set.range (e ∘ Fin.castAdd k₁) := by
  ext i
  simp [chamberLengthFaceZeros, Set.mem_preimage]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, by rw [hj, Equiv.apply_symm_apply]⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, by rw [← hj, Equiv.symm_apply_apply]⟩

/-- For the original complete parent the same readout starts at its literal
zero-length marked slice. Its child lengths retain the physical cut values. -/
def originalCompleteChamberJointModuli (Z₀ : BorderedWP.ZeroSliceIdentification P₁) :
    MarkedClass P₁ →
      TotalModuli (W.typeData g₁ m₁ st).referencePeripheral
        (e.symm ⁻¹' chamberLengthFaceZeros (k := k₁) (univ : Set (Fin n₁)) label) :=
  let zeros : LengthFace n₁ (univ : Set (Fin n₁)) := ⟨fun _ => 0, by simp⟩
  originalChamberJointModuli st e M hSub hN label hLabel ∘
    markedSlice P₁ zeros ∘ Z₀.marked.symm

theorem continuous_originalCompleteChamberJointModuli (Z₀ : BorderedWP.ZeroSliceIdentification P₁) :
    Continuous (originalCompleteChamberJointModuli st e M hSub hN label hLabel Z₀) :=
  (continuous_originalChamberJointModuli st e M hSub hN label hLabel).comp
    ((continuous_markedSlice _ _).comp Z₀.marked.symm.continuous)

end UnmarkedReadout

end WP.V5.BoundaryRelabelProposal
