import Papers.WP.Proof.Local.DisjointCarriers.MarkedBoundaryPrimitiveReadout
import Papers.WP.Proof.Local.DisjointCarriers.SewnPieceReadout
import Papers.WP.Proof.Local.WordMinimum.Axis

/-! The physical signed wall identifies its boundary deck class through
the coherent lift of the same actual cut stabilizer. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

universe u v
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.CutComponentFamily WP.V5.Local.WordMinimum
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory FiniteCut.IntrinsicBoundary
open WP.Geometry.HyperbolicCusps

variable (B : BorderedGeometry.{u,v}) (hComplete : B.surface.domain = univ)
  (hReg : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
  {n r : ℕ}

local instance sewnMarkedBoundaryDiscrete : DiscreteTopology l.group :=
  source_lift_discrete B.surface l
local instance sewnMarkedBoundaryFree : IsCancelSMul l.group ℍ :=
  source_lift_free B.surface l

variable (κ : Fin r → Classes.Primitive l.group) (hi : Function.Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (β : Fin n ≃ ParabolicCuspClass l.group)
  (c : Fin (WP.V5.Stage1.OriginalMarkedCut.cutData B hComplete l κ hi hs hd β).components)

local notation "F" => orderedCut l.group κ
local notation "hS" => orderedCut_simple l.group κ hs
local notation "hD" => orderedCut_disjoint l.group κ hd
local notation "hf" => source_lift_finite_area B.surface hComplete l
local notation "v" => (componentEquiv l.group κ hi hs hd hf β).symm c
local notation "z" => GlobalFactory.lift l.group F v
local notation "hz" => lift_mem l.group F v
local notation "Γ" => componentGroup B hComplete hReg l κ hi hs hd β c
local notation "N" => WP.V5.Stage1.OriginalMarkedCut.pieceAt B hComplete l κ hi hs hd β c

/-- The exact boundary-deck condition used by the reindexed original WP
child readout, obtained from its specified signed lifted wall. -/
theorem original_component_boundary_deck_of_signed_lift
    (j : Fin (N).model.boundaries) (edge : Fin r) (d : l.group)
    (hL : axisLift l.group (κ edge) d ⊆ frontier (pieceDomain l.group F z))
    (hLabel : (WP.V5.Stage1.OriginalMarkedCut.halfSideEquiv B hComplete l κ hi hs hd β c j).val =
      (edge,finTwoEquiv.symm (cutLiftSide l.group z (κ edge) d)))
    (a : PSLAxis Γ) (ha : range a.axis = axisLift l.group (κ edge) d) :
    pslConjugateOrInverse a.deck ((componentBoundaries B hComplete hReg l κ hi hs hd β c).axis j).deck := by
  let m := componentLift B hReg l F z
  let _ : IsCancelSMul m.group ℍ := inferInstanceAs (IsCancelSMul (pieceGroup l.group F z) ℍ)
  let E := axisDeckEquiv Γ m
  let b := nativePrimitiveAxis Γ m a
  have hB : E b.deck = a.deck := by
    change m.equivalence ((deckEquiv m.group).symm (deckEquiv m.group (m.equivalence.symm a.deck))) = _
    rw [MulEquiv.symm_apply_apply,MulEquiv.apply_symm_apply]
  have hRaw := factory_boundary_conjugate_of_signed_lift l.group κ hi hs hd hf β c j edge d
    hL hLabel b ((congrArg Set.range (nativePrimitiveAxis_axis Γ m a)).trans ha)
  let w := cutBoundaryAxis l.group F hS hD z hz (boundaryOrder B hComplete l F hS hD z hz j)
  have hRaw' : conjugateOrInverse b.deck w.deck := hRaw
  change pslConjugateOrInverse a.deck (E w.deck)
  rw [← hB]
  obtain ⟨q,hq | hq⟩ := hRaw'
  · refine ⟨E q,Or.inl ?_⟩
    simpa only [map_mul,map_inv] using congrArg E hq
  · refine ⟨E q,Or.inr ?_⟩
    simpa only [map_mul,map_inv] using congrArg E hq

end WP.V5.Stage1.DisjointCarriers
