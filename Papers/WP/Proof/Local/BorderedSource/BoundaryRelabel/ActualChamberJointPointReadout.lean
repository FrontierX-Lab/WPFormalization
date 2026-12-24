import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalChamberJointCoordinates
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalFourEndedRelativeJointChart

/-! On every actual ambient marked point, the local four-ended chart
reads the literal restricted holonomy at its true external lengths. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open Set Function Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Local.Statements

private theorem continuous_original_fixed_marked_slice {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) {Z : Set (Fin n)} (L : LengthFace n Z) :
    Continuous (markedSlice P L) := by
  unfold markedSlice
  apply continuous_quot_map
  exact (continuous_const.prodMk continuous_subtype_val).subtype_mk _

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}

/-- Read the unique local positive length and real phase from the native
four-ended chamber of an actual ambient marked point. -/
def actualFourEndedChamberPointRead (J : ClassicalBorderedSlices W) (hs : Stable 0 4)
    {R : CofiniteSurfaceGroup} {Γ : SurfaceGroup} {a k n : ℕ}
    (e : Fin (a+k) ≃ Fin 4) {Q : PeripheralSystem Γ a} {B : BoundarySystem Γ k}
    (M : CoreMarking (W.typeData 0 4 hs).reference Γ
      (reindexPeripheral (W.typeData 0 4 hs).referencePeripheral e) Q B)
    (hSub : Deck Γ ≤ Deck R.val) (hNonempty : (interior (coreDomain (Deck Γ))).Nonempty)
    {P₀ : PeripheralSystem R.val n} {Z : Set (Fin n)} (label : Fin a → Fin n)
    (hLabel : ∀ j, pslConjugateOrInverse (P₀.generator (label j))
      (markedChamberDeckEmbedding (R := R) M hSub
        ((reindexPeripheral (W.typeData 0 4 hs).referencePeripheral e).generator (Fin.castAdd k j))))
    (L : LengthFace n Z) : BorderedWP.MarkedClass P₀ L.val →
      LengthFace 4 (e.symm ⁻¹' chamberLengthFaceZeros (k := k) Z label) × LocalWaistCoordinates :=
  fun x => let q := originalChamberJointCoordinates J hs e M hSub hNonempty label hLabel (markedSlice P₀ L x)
    (q.1,fourEndedWaistCoordinates q.2)

variable (J : ClassicalBorderedSlices W) (hs : Stable 0 4)

variable {R : CofiniteSurfaceGroup} {Γ : SurfaceGroup} {a k n : ℕ}
  (e : Fin (a+k) ≃ Fin 4) {Q : PeripheralSystem Γ a} {B : BoundarySystem Γ k}

local notation "P₁" => (W.typeData 0 4 hs).referencePeripheral
local notation "S₁" => (W.typeData 0 4 hs).reference

variable (M : CoreMarking (W.typeData 0 4 hs).reference Γ
    (reindexPeripheral (W.typeData 0 4 hs).referencePeripheral e) Q B)
  (hSub : Deck Γ ≤ Deck R.val) (hNonempty : (interior (coreDomain (Deck Γ))).Nonempty)
  {P₀ : PeripheralSystem R.val n} {Z : Set (Fin n)} (label : Fin a → Fin n)
  (hLabel : ∀ j, pslConjugateOrInverse (P₀.generator (label j))
    (markedChamberDeckEmbedding (R := R) M hSub
      ((reindexPeripheral (W.typeData 0 4 hs).referencePeripheral e).generator (Fin.castAdd k j))))
  (L : LengthFace n Z)

local notation "Z₁" => e.symm ⁻¹' chamberLengthFaceZeros (k := k) Z label
local notation "I" => markedChamberDeckEmbedding (R := R) M hSub

theorem measurable_actualFourEndedChamberPointRead :
    Measurable (actualFourEndedChamberPointRead J hs e M hSub hNonempty label hLabel L) := by
  have hf := (measurable_originalChamberJointCoordinates J hs e M hSub hNonempty label hLabel (Z := Z)).comp
    (continuous_original_fixed_marked_slice P₀ L).measurable
  exact hf.fst.prodMk (fourEndedWaistCoordinates.measurable.comp hf.snd)

/-- Any representative of the literal chamber holonomy gives the same
actual local fixed-length chart coordinates in the original family. -/
theorem actualFourEndedChamberPointRead_exact_marked_holonomy
    (rho : BorderedWP.MarkedRepresentation P₀ L.val) (L₁ : LengthFace 4 Z₁)
    (hL : L₁.val = actualMarkedChamberLengths M hSub rho label ∘ e.symm)
    (tau : BorderedWP.MarkedRepresentation P₁ L₁.val)
    (hTau : tau.val = restrictMarkedHolonomy (I) rho.val) :
    actualFourEndedChamberPointRead J hs e M hSub hNonempty label hLabel L
      (BorderedWP.toMarkedClass rho) = (L₁,fourEndedWaistCoordinates
        (((J.typeSource 0 4 hs).family.coordinates L₁.val L₁.nonnegative).chart
          (BorderedWP.toMarkedClass tau))) := by
  let data := unindexTotalMarkedClass P₁ e ∘
    restrictChamberTotalMarkedClass M hSub hNonempty label hLabel (Z := Z)
  have he : data (markedSlice P₀ L (BorderedWP.toMarkedClass rho)) =
      markedSlice P₁ L₁ (BorderedWP.toMarkedClass tau) := by
    change Quot.mk _ _ = Quot.mk _ _
    apply congrArg (Quot.mk _)
    apply Subtype.ext
    refine Prod.ext (Subtype.ext hL.symm) hTau.symm
  change let q := (J.joint 0 4 hs Z₁).chart (data (markedSlice P₀ L (BorderedWP.toMarkedClass rho)))
    (q.1,fourEndedWaistCoordinates q.2) = _
  rw [he,(J.joint 0 4 hs Z₁).chart_slice]

#print axioms measurable_actualFourEndedChamberPointRead
#print axioms actualFourEndedChamberPointRead_exact_marked_holonomy

end WP.V5.BoundaryRelabelProposal
