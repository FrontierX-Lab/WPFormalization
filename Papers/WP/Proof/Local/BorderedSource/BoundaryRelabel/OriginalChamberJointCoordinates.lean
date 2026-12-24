import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberLengthFace
import Papers.WP.Proof.Local.ActualCutComponentFamily.Relabel
import Papers.WP.Proof.Local.BorderedSource.NativeFamily

/-! Use the actual joint FN source for the same restricted chamber,
with only its original boundary index order restored. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreMarking WP.V5.Local.CoreCover
open WP.V5.Local.BorderedSource WP.V5.Local.CuspLabels WP.V5.CutComponentFamily

private def unindexLengthFace {b m : ℕ} (e : Fin b ≃ Fin m) {Z : Set (Fin b)}
    (L : LengthFace b Z) : LengthFace m (e.symm ⁻¹' Z) :=
  ⟨L.val ∘ e.symm, fun i => L.property (e.symm i)⟩

private theorem continuous_unindexLengthFace {b m : ℕ} (e : Fin b ≃ Fin m) {Z : Set (Fin b)} :
    Continuous (unindexLengthFace e (Z := Z)) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => (continuous_apply (e.symm i)).comp continuous_subtype_val

private def unindexTotalRepresentation {R : CofiniteSurfaceGroup} {b m : ℕ}
    (P : PeripheralSystem R.val m) (e : Fin b ≃ Fin m) {Z : Set (Fin b)}
    (rho : TotalRepresentation (reindexPeripheral P e) Z) :
    TotalRepresentation P (e.symm ⁻¹' Z) := by
  let L := unindexLengthFace e rho.val.1
  have he : L.val ∘ e = rho.val.1.val := by
    funext i
    change rho.val.1.val (e.symm (e i)) = rho.val.1.val i
    rw [e.symm_apply_apply]
  exact ⟨(L,rho.val.2),unindexMixedAdmissible P e L.val rho.val.2 (he.symm ▸ rho.property)⟩

/-- Restore the label order of the original joint source, retaining the
same holonomy and exactly the corresponding lengths throughout the face. -/
def unindexTotalMarkedClass {R : CofiniteSurfaceGroup} {b m : ℕ}
    (P : PeripheralSystem R.val m) (e : Fin b ≃ Fin m) {Z : Set (Fin b)} :
    TotalMarkedClass (reindexPeripheral P e) Z → TotalMarkedClass P (e.symm ⁻¹' Z) :=
  Quot.map (unindexTotalRepresentation P e) (fun _ _ h =>
    ⟨congrArg (unindexLengthFace e) h.1,h.2⟩)

theorem continuous_unindexTotalMarkedClass {R : CofiniteSurfaceGroup} {b m : ℕ}
    (P : PeripheralSystem R.val m) (e : Fin b ≃ Fin m) {Z : Set (Fin b)} :
    Continuous (unindexTotalMarkedClass P e (Z := Z)) := by
  apply continuous_quot_map
  exact (((continuous_unindexLengthFace e).comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _

universe u v w
open WP WP.External WP.External.HyperbolicPacking WP.V5.Local.WPSource WP.V5.Local.Statements

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  {W : ClassicalWPSource SB} (J : ClassicalBorderedSlices W)

variable {R : CofiniteSurfaceGroup} {Γ : SurfaceGroup} {a k n g m : ℕ}
  (hs : Stable g m) (e : Fin (a+k) ≃ Fin m)
  {Q : PeripheralSystem Γ a} {B : BoundarySystem Γ k}
  (M : CoreMarking (W.typeData g m hs).reference Γ
    (reindexPeripheral (W.typeData g m hs).referencePeripheral e) Q B)
  (hSub : Deck Γ ≤ Deck R.val) (hNonempty : (interior (coreDomain (Deck Γ))).Nonempty)
  {P₀ : PeripheralSystem R.val n} {Z : Set (Fin n)} (label : Fin a → Fin n)
  (hLabel : ∀ j, pslConjugateOrInverse (P₀.generator (label j))
      (markedChamberDeckEmbedding (R := R) M hSub
        ((reindexPeripheral (W.typeData g m hs).referencePeripheral e).generator (Fin.castAdd k j))))

/-- Read the actual local FN coordinates of the restricted marked chamber
using the same original joint source, in particular for the type (0,4). -/
def originalChamberJointCoordinates :
    TotalMarkedClass P₀ Z →
      LengthFace m (e.symm ⁻¹' chamberLengthFaceZeros (k := k) Z label) × PositiveFNDomain g m :=
  (J.joint g m hs _).chart ∘
    unindexTotalMarkedClass (W.typeData g m hs).referencePeripheral e ∘
    restrictChamberTotalMarkedClass M hSub hNonempty label hLabel

theorem measurable_originalChamberJointCoordinates :
    Measurable (originalChamberJointCoordinates J hs e M hSub hNonempty label hLabel (Z := Z)) :=
  (J.joint g m hs _).chart.measurable.comp
    ((continuous_unindexTotalMarkedClass _ e).measurable.comp
      (continuous_restrictChamberTotalMarkedClass M hSub hNonempty label hLabel).measurable)

/-- The first coordinate of the original joint chart is the exact
physical boundary vector, in its original label order. -/
theorem originalChamberJointCoordinates_lengths
    (rho : TotalRepresentation P₀ Z) (i : Fin m) :
    ((originalChamberJointCoordinates J hs e M hSub hNonempty label hLabel
      (Quot.mk _ rho)).1).val i =
      actualMarkedChamberLengths M hSub
        (⟨rho.val.2,rho.property⟩ : BorderedWP.MarkedRepresentation P₀ rho.val.1.val)
        label (e.symm i) := by
  let P := (W.typeData g m hs).referencePeripheral
  let Z' := e.symm ⁻¹' chamberLengthFaceZeros (k := k) Z label
  have hFirst (r : TotalRepresentation P Z') :
      ((J.joint g m hs Z').chart (Quot.mk _ r)).1.val i = r.val.1.val i := by
    let x : BorderedWP.MarkedRepresentation P r.val.1.val := ⟨r.val.2,r.property⟩
    have hx : (Quot.mk _ r : TotalMarkedClass P Z') =
        markedSlice P r.val.1 (BorderedWP.toMarkedClass x) := rfl
    rw [hx,(J.joint g m hs Z').chart_slice]
  exact hFirst _

#print axioms originalChamberJointCoordinates_lengths
#print axioms continuous_unindexTotalMarkedClass
#print axioms measurable_originalChamberJointCoordinates

end WP.V5.BoundaryRelabelProposal
