import Papers.WP.Proof.Local.DisjointCarriers.CanonicalCarrierInterior
import Papers.WP.Proof.Local.DisjointCarriers.ExactFilledJointCut

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w uB vB
open Set
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Stage1.DisjointCarriers

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.SupportConjugation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.PrimitiveNetwork
open WP.V5.Stage1.FinitePrimitive WP.V5.CarrierCut WP.V5.CarrierRootedCut
open WP.V5.CutComponentFamily WP.V5.CutFillingPrimitive WP.V5.NSSecond
open WP.V5.Stage1.CarrierSourceExistence
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps

variable (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))

local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l

/-- The original two carrier children and all two-sided cut incidences use the
explicit hull interiors and their boundary catalogues. -/
theorem canonical_nonsimple_pair_joint_cut {n : ℕ} (β : Fin n ≃ ParabolicCuspClass l.group)
    (γ δ : B.curves.Primitive) (hγ : ¬ SimpleTrace B γ) (hδ : ¬ SimpleTrace B δ)
    (hTraces : Disjoint (B.curves.trace γ) (B.curves.trace δ)) :
    let Y := canonicalCarrierInterior B γ
    let Z := canonicalCarrierInterior B δ
    let U := canonicalCarrierBoundaryCatalogue B γ
    let V := canonicalCarrierBoundaryCatalogue B δ
    let F := U ∪ V
    let κ := nativeEdges B hc l F
    let hi := nativeEdges_injective B hc l F
    ∃ (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
        (Ico 0 (Classes.length l.group (κ e))))
      (hd : ∀ e e', e ≠ e' → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ e'))),
      let D := cutData B hc l κ hi hs hd β
      let Q := pieceAt B hc l κ hi hs hd β
      Disjoint Y Z ∧
        (∀ a ∈ U, a ∉ V → Disjoint (B.curves.trace a) (closure Z)) ∧
        (∀ a ∈ V, a ∉ U → Disjoint (B.curves.trace a) (closure Y)) ∧
        (∀ a : Fin D.components, WP.Stable (D.genus a) (D.boundaryCount a)) ∧
        D.ConnectedWithin Finset.univ ∧
        ∃ c d : Fin D.components, c ≠ d ∧
          Y = (Q c).point '' intrinsicInterior (Q c).model ∧
          Z = (Q d).point '' intrinsicInterior (Q d).model ∧
          (∀ e : Fin F.card, ∃ b : Fin 2, D.edgeVertex (e,b) = c ∨ D.edgeVertex (e,b) = d) ∧
          (∀ e : Fin F.card, sourceCurve B hc l κ e ∈ U ∩ V ↔
            ∃ b b' : Fin 2, b ≠ b' ∧ D.edgeVertex (e,b) = c ∧ D.edgeVertex (e,b') = d) := by
  dsimp only
  rw [canonicalCarrierBoundaryCatalogue_eq_normalized B hc l γ hγ,
    canonicalCarrierBoundaryCatalogue_eq_normalized B hc l δ hδ,
    canonicalCarrierInterior_eq_actual B hc l γ hγ,
    canonicalCarrierInterior_eq_actual B hc l δ hδ]
  let SP := originalSupportingPieces B hc l
  let Y := nonsimpleCarrierImage B hc l γ hγ
  let Z := nonsimpleCarrierImage B hc l δ hδ
  let hYZ := actual_nonsimple_carrier_images_disjoint B hc l γ δ hγ hδ hTraces
  let U := boundaryCatalogue B (normalizedPiece B hc l SP Y)
  let V := boundaryCatalogue B (normalizedPiece B hc l SP Z)
  let F := U ∪ V
  let hSimple := nativeEdges_simple B hc l F (disjoint_carrier_union_catalogue_simple B hc l SP SP Y Z)
  let hDisjoint := nativeEdges_disjoint B hc l F (fun a ha b hb hab =>
    disjoint_carrier_union_catalogue_disjoint B hc l SP SP Y Z hYZ a b ha hb hab)
  exact ⟨hSimple, hDisjoint, actual_nonsimple_pair_joint_cut B hc l β γ δ hγ hδ hTraces⟩

end WP.V5.Stage1.DisjointCarriers
