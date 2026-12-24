import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStockParent

/-! An internal ambient twist is the corresponding physical child twist. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

open WP.Geometry.HyperbolicGaps.Normal.BasedPair

open WP.V5.Local.CutNielsen WP.V5.Local.BasedCarrier WP.V5.Local.Statements
namespace Trinion.Stock

open WP.V5.Local.CosetUnfolding

variable {R Z : CofiniteSurfaceGroup} {r n g m h p q : ℕ}
  {A : Fin r → PSLAxis R.val} (c : Vertex R.val A) {G : SurfaceGroup}
  {P : PeripheralSystem R.val n} {Q : PeripheralSystem Z.val m}
  {P' : PeripheralSystem Z.val (p + q)} {Q' : PeripheralSystem G p} {B' : BoundarySystem G q}
  (D : ReferencePants R P g) (T : ReferencePants Z Q h)
  (J : Deck Z.val →* Deck R.val) (M : CoreMarking Z G P' Q' B')

local notation "H" => componentSurface R.val A c
local notation "incl" =>
  Subgroup.inclusion (subgroupPSL_le R.val (CutTree.componentStabilizer R.val A c))

theorem shift (hG : Deck G = Deck H)
    (hJ : ∀ d, (J d : PSL2) = (M.equivalence d : PSL2)) (ha : IsSimpleCut R.val A)
    (i : Fin (pantsDimension g n)) (j : Fin (pantsDimension h m))
    (hMatch : (D.axis i).deck = J (T.axis j).deck)
    (hInside : range (D.axis i).axis ⊆ CutTree.componentRegion R.val A c) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ {L : Fin n → ℝ} {L' : Fin m → ℝ} (C : BorderedWP.ClassicalFNCoordinates T L')
        (ρ τ : BorderedWP.MarkedRepresentation P L) (u v : BorderedWP.MarkedRepresentation Q L'),
        u.val = restrictMarkedHolonomy J ρ.val → v.val = restrictMarkedHolonomy J τ.val →
        ∀ t : ℝ, BorderedWP.PhysicalTwistRelation D i ρ τ t →
          C.chart (BorderedWP.toMarkedClass v) =
            borderedFNTwistCoordinate j (C.chart (BorderedWP.toMarkedClass u)) (ε*t) := by
  have he : G = H := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    exact congrArg SetLike.coe hG
  let N := M.equalSurface he
  have heq : J = (incl).comp N.equivalence.toMonoidHom := by
    ext d
    rw [hJ]
    change _ = (N.equivalence d : PSL2)
    simp only [N,CoreMarking.equalSurface_equivalence,MulEquiv.trans_apply,equalSurfaceDeck_coe]
  have hd : incl (N.equivalence (T.axis j).deck) = (D.axis i).deck := by
    rw [hMatch,heq]
    rfl
  let b : PSLAxis H := {
    deck := N.equivalence (T.axis j).deck
    axis := (D.axis i).axis
    isometry := (D.axis i).isometry
    period := (D.axis i).period
    period_pos := (D.axis i).period_pos
    translates := by
      intro s
      change (incl (N.equivalence (T.axis j).deck) : PSL2) • _ = _
      rw [hd]
      exact (D.axis i).translates s
    primitive := by
      intro u k hk e
      apply (D.axis i).primitive (incl u) k hk
      rw [←map_pow,e,hd] }
  have hA := original_append_internal_simple_cut R.val A (D.axis i) ha
    (D.simple i) (fun _ hx => (hInside hx).1)
  apply original_inherited_physical_cuff_coordinate_covariance D T i j J
  rw [heq]
  exact exists_original_internal_cuff_matched_marking R.val A c Z (T.axis j) (T.sides j)
    (D.axis i) (D.sides i) N.equivalence N.plane N.oriented N.equivariant b hInside
    ⟨1,Or.inl (by simp [b])⟩ ⟨1,Or.inl (by simpa only [one_mul,inv_one,mul_one] using hd)⟩
    (T.simple j) hA

end Trinion.Stock
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
