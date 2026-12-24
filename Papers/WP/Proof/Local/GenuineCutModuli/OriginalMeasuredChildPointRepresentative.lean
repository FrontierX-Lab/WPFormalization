import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChamberJointRepresentationReadout
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedWindowChildSliceTransport

/-! The original joint coordinates give literal restricted holonomy
representatives for the very same measured marked child point. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels WP.V5.Local.BorderedSource
open WP.V5.BoundaryRelabelProposal WP.V5.CutComponentFamily

universe u v w
variable {Ψ : PsiTheory} {WG : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} WG} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {W : ClassicalWPSource SB} (Slices : ClassicalBorderedSlices W)
  {n k : ℕ} (D : MulticurveCutData n k) (stable : ∀ c, Stable (D.genus c) (D.boundaryCount c))
  (c : Fin D.components)

local notation "S" => W.typeData (D.genus c) (D.boundaryCount c) (stable c)
local notation "P" => (S).referencePeripheral
local notation "C" => (Slices.typeSource _ _ (stable c)).family

/-- Representatives of the selected actual measured child point are
literal restrictions of the same ambient marked representation. -/
theorem original_measured_child_point_rep_of_reference_coordinates
  {R : CofiniteSurfaceGroup} {Γ : SurfaceGroup} {a b : ℕ}
  (ord : Fin (a+b) ≃ Fin (D.boundaryCount c))
  {Q : PeripheralSystem Γ a} {B : BoundarySystem Γ b}
  (M : CoreMarking (S).reference Γ (reindexPeripheral P ord) Q B)
  (hSub : Deck Γ ≤ Deck R.val) (hN : (interior (coreDomain (Deck Γ))).Nonempty)
  (P₀ : PeripheralSystem R.val n) (label : Fin a → Fin n)
  (hLabel : ∀ j, pslConjugateOrInverse (P₀.generator (label j))
    (markedChamberDeckEmbedding M hSub ((reindexPeripheral P ord).generator (Fin.castAdd b j))))
    (ρ : BorderedWP.MarkedRepresentation P₀ (fun _ => 0)) (p : MarkedParameters W D stable) :
    let τ : TotalRepresentation P₀ univ := ⟨(zeroFace n,ρ.val),ρ.property⟩
    let q := originalChamberJointCoordinates Slices (stable c) ord M hSub hN label hLabel
      (Quot.mk _ τ : TotalMarkedClass P₀ univ)
    q.1.val = D.boundaryLengths p.1.val c →
    ((C).coordinates _ (cutLengthFace D p.1 c).nonnegative).chart (p.2 c) = q.2 →
    ∃ σ : PieceRepresentation W D stable p.1.val c,
      σ.val = restrictMarkedHolonomy (markedChamberDeckEmbedding M hSub) ρ.val ∧
      BorderedWP.toMarkedClass σ = p.2 c := by
  intro τ q hLength hChart
  have hActual : q.1.val ∘ ord = actualMarkedChamberLengths M hSub ρ label := by
    funext i
    have h := originalChamberJointCoordinates_lengths Slices (stable c) ord M hSub hN label hLabel τ (ord i)
    rwa [ord.symm_apply_apply] at h
  obtain ⟨u,hu,hU⟩ := original_chamber_joint_representation_readout Slices (stable c) ord M hSub hN
    label hLabel τ q.1 hActual
  obtain ⟨v,hv,hMarked⟩ := original_marked_child_rep_of_slice_coordinate Slices D stable p p.1 rfl c
    q.1 hLength u (hU.trans hChart.symm)
  exact ⟨v,hv.trans hu,hMarked⟩

end WP.V5.GenuineChildCut
