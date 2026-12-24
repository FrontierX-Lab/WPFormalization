import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualChamberJointPointReadout
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualChamberSpectatorTwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberSignedTwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ReferenceOneCuffSeparating

/-! The original measured local read has the actual waist twist speed
and ignores every original spectator cuff outside its retained chamber. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Set Function Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Local.Statements WP.V5.CutComponentFamily

/-- The native single positive length is fixed by the real waist move. -/
theorem fourEndedWaistCoordinates_physical_twist (i : Fin (pantsDimension 0 4))
    (p : PositiveFNDomain 0 4) (t : ℝ) :
    fourEndedWaistCoordinates (borderedFNTwistCoordinate i p t) =
      ((fourEndedWaistCoordinates p).1,(fourEndedWaistCoordinates p).2+t) := by
  let _ : Subsingleton (Fin (pantsDimension 0 4)) := by
    change Subsingleton (Fin 1)
    infer_instance
  refine Prod.ext ?_ ?_
  · rfl
  · simp [fourEndedWaistCoordinates,borderedFNTwistCoordinate]
    exact fun h => (h (Subsingleton.elim _ _)).elim

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}
  (J : ClassicalBorderedSlices W) (hs : Stable 0 4)
  {R : CofiniteSurfaceGroup} {Γ : SurfaceGroup} {a k n g : ℕ}
  (e : Fin (a+k) ≃ Fin 4) {Q : PeripheralSystem Γ a} {B : BoundarySystem Γ k}
  (M : CoreMarking (W.typeData 0 4 hs).reference Γ
    (reindexPeripheral (W.typeData 0 4 hs).referencePeripheral e) Q B)
  (hSub : Deck Γ ≤ Deck R.val) (hNonempty : (interior (coreDomain (Deck Γ))).Nonempty)
  {P₀ : PeripheralSystem R.val n} {Z : Set (Fin n)} (label : Fin a → Fin n)
  (hLabel : ∀ j, pslConjugateOrInverse (P₀.generator (label j))
    (markedChamberDeckEmbedding (R := R) M hSub
      ((reindexPeripheral (W.typeData 0 4 hs).referencePeripheral e).generator (Fin.castAdd k j))))
  (L : LengthFace n Z)

local notation "P₁" => (W.typeData 0 4 hs).referencePeripheral
local notation "E" => (W.typeData 0 4 hs).pants
local notation "Z₁" => e.symm ⁻¹' chamberLengthFaceZeros (k := k) Z label
local notation "I" => markedChamberDeckEmbedding (R := R) M hSub
local notation "readPt" => actualFourEndedChamberPointRead J hs e M hSub hNonempty label hLabel L

include hNonempty hLabel in
/-- At its exact external lengths the original raw restricted holonomy
is an actual marked representative of the native local mixed slice. -/
def actualFourEndedChamberRepresentative
    (rho : BorderedWP.MarkedRepresentation P₀ L.val) (L₁ : LengthFace 4 Z₁)
    (hL : L₁.val = actualMarkedChamberLengths M hSub rho label ∘ e.symm) :
    BorderedWP.MarkedRepresentation P₁ L₁.val := by
  refine ⟨restrictMarkedHolonomy (I) rho.val,?_⟩
  apply unindexMixedAdmissible P₁ e
  have he : L₁.val ∘ e = actualMarkedChamberLengths M hSub rho label := by
    funext j
    change L₁.val (e j) = _
    rw [hL,Function.comp_apply,e.symm_apply_apply]
  rw [he]
  exact actual_markedChamber_restriction_mixedAdmissible M hSub rho label hLabel hNonempty

/-- A true spectator nowhere crossing the local chamber leaves its
actual marked point and both original chart readings unchanged. -/
theorem actualFourEndedChamberPointRead_spectator
    (D : ReferencePants R P₀ g) (i : Fin (pantsDimension g n)) (U : Set ℍ)
    (hU : IsPreconnected U) (hNon : U.Nonempty) (hAway : U ⊆ cutComplement (D.axis i))
    (hInv : ∀ d : Deck (W.typeData 0 4 hs).reference.val, ∀ z ∈ U, ((I) d : PSL2) • z ∈ U)
    (rho tau : BorderedWP.MarkedRepresentation P₀ L.val) (t : ℝ)
    (hTw : BorderedWP.PhysicalTwistRelation D i rho tau t)
    (L₁ : LengthFace 4 Z₁)
    (hOld : L₁.val = actualMarkedChamberLengths M hSub rho label ∘ e.symm)
    (hNew : L₁.val = actualMarkedChamberLengths M hSub tau label ∘ e.symm) :
    readPt (BorderedWP.toMarkedClass tau) = readPt (BorderedWP.toMarkedClass rho) := by
  let x := actualFourEndedChamberRepresentative hs e M hSub (hNonempty := hNonempty) label (hLabel := hLabel) L rho L₁ hOld
  let y := actualFourEndedChamberRepresentative hs e M hSub (hNonempty := hNonempty) label (hLabel := hLabel) L tau L₁ hNew
  have he := original_marked_chamber_spectator_twist_conjugate_of_containment D i (I) U
    hU hNon hAway hInv rho tau t hTw
  have hClass : BorderedWP.toMarkedClass x = BorderedWP.toMarkedClass y := Quot.sound he
  rw [actualFourEndedChamberPointRead_exact_marked_holonomy J hs e M hSub hNonempty label hLabel L rho L₁ hOld x rfl,
    actualFourEndedChamberPointRead_exact_marked_holonomy J hs e M hSub hNonempty label hLabel L tau L₁ hNew y rfl,
    hClass]

/-- The actual local chart reads a selected ambient twist at the real
time supplied by the signed primitive and its two original shores. -/
theorem actualFourEndedChamberPointRead_active_waist
    (D : ReferencePants R P₀ g) (i : Fin (pantsDimension g n)) (j : Fin (pantsDimension 0 4))
    (s : ℤ) (hsign : s = 1 ∨ s = -1) (flip : Bool)
    (hDeck : (I) ((E).axis j).deck = (D.axis i).deck^s)
    (hLeft : ∀ d ∈ componentStabilizer ((E).axis j) ((E).sides j).left,
      (I) d ∈ componentStabilizer (D.axis i) (if flip then (D.sides i).right else (D.sides i).left))
    (hRight : ∀ d ∈ componentStabilizer ((E).axis j) ((E).sides j).right,
      (I) d ∈ componentStabilizer (D.axis i) (if flip then (D.sides i).left else (D.sides i).right))
    (rho tau : BorderedWP.MarkedRepresentation P₀ L.val) (t : ℝ)
    (hTw : BorderedWP.PhysicalTwistRelation D i rho tau t)
    (L₁ : LengthFace 4 Z₁)
    (hOld : L₁.val = actualMarkedChamberLengths M hSub rho label ∘ e.symm)
    (hNew : L₁.val = actualMarkedChamberLengths M hSub tau label ∘ e.symm) :
    let a := readPt (BorderedWP.toMarkedClass rho)
    let t₁ := if flip then -((s : ℝ)*t) else (s : ℝ)*t
    readPt (BorderedWP.toMarkedClass tau) = (a.1,(a.2.1,a.2.2+t₁)) := by
  let x := actualFourEndedChamberRepresentative hs e M hSub (hNonempty := hNonempty) label (hLabel := hLabel) L rho L₁ hOld
  let y := actualFourEndedChamberRepresentative hs e M hSub (hNonempty := hNonempty) label (hLabel := hLabel) L tau L₁ hNew
  let C := (J.typeSource 0 4 hs).family.coordinates L₁.val L₁.nonnegative
  have h := original_marked_chamber_signed_twist_coordinate D E i j (I) s hsign hDeck flip
    hLeft hRight (original_four_cusp_reference_separating_presentation E j) C rho tau x y rfl rfl t hTw
  rw [actualFourEndedChamberPointRead_exact_marked_holonomy J hs e M hSub hNonempty label hLabel L rho L₁ hOld x rfl,
    actualFourEndedChamberPointRead_exact_marked_holonomy J hs e M hSub hNonempty label hLabel L tau L₁ hNew y rfl]
  change (L₁,fourEndedWaistCoordinates (C.chart (BorderedWP.toMarkedClass y))) = _
  rw [h,fourEndedWaistCoordinates_physical_twist]

#print axioms fourEndedWaistCoordinates_physical_twist
#print axioms actualFourEndedChamberRepresentative
#print axioms actualFourEndedChamberPointRead_spectator
#print axioms actualFourEndedChamberPointRead_active_waist

end WP.V5.BoundaryRelabelProposal
