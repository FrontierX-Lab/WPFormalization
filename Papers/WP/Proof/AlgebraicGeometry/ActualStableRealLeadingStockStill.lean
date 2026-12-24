import Papers.WP.Proof.Local.FilledComponent.ComponentTopology
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStockTwist

/-! All twists disjoint from one open chamber preserve its exact marked point. -/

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

theorem still (hG : Deck G = Deck H)
    (hJ : ∀ d, (J d : PSL2) = (M.equivalence d : PSL2))
    (i : Fin (pantsDimension g n))
    (hAvoid : ∀ w ∈ CutTree.componentRegion R.val A c,
      Representation.projection R.val w ∉ pslAxisTrace R.val (D.axis i))
    {L : Fin n → ℝ} {L' : Fin m → ℝ}
    (ρ τ : BorderedWP.MarkedRepresentation P L) (u v : BorderedWP.MarkedRepresentation Q L')
    (hu : u.val = restrictMarkedHolonomy J ρ.val)
    (hv : v.val = restrictMarkedHolonomy J τ.val)
    (t : ℝ) (ht : BorderedWP.PhysicalTwistRelation D i ρ τ t) :
    BorderedWP.toMarkedClass u = BorderedWP.toMarkedClass v := by
  let U := CutTree.componentRegion R.val A c
  have hAway : U ⊆ cutComplement (D.axis i) := by
    intro w hw h
    obtain ⟨d,y,hy,rfl⟩ := mem_iUnion.mp h
    exact hAvoid _ hw ⟨y,hy,(projection_smul R.val d y).symm⟩
  have hInv (d : Deck Z.val) (x : ℍ) (hx : x ∈ U) : (J d : PSL2) • x ∈ U := by
    have hd : (J d : PSL2) ∈ Deck H := by
      rw [←hG,hJ]
      exact (M.equivalence d).property
    have hFixed : CutTree.componentAction R.val A (J d) c = c := by
      obtain ⟨e,he,h⟩ := hd
      have h' : e = J d := Subtype.ext h
      exact h' ▸ he
    dsimp only [U]
    rw [←hFixed,CutTree.componentRegion_move]
    exact mem_image_of_mem _ hx
  have h := original_marked_chamber_spectator_twist_conjugate_of_containment D i J U
    (WP.V5.Local.FilledComponent.componentRegion_preconnected R.val A c)
    (componentRegion_nonempty R.val A c)
    hAway hInv ρ τ t ht
  exact Quot.sound (by simpa only [hu,hv] using h)

end Trinion.Stock
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
