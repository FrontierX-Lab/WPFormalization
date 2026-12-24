import Papers.WP.Proof.Local.CutEdgeReindex.Orientation
import Papers.WP.Proof.Local.CarrierPatternReconstruction.Physical

/-! Literal finite matching data for the original source pattern. A matching
is an ACTUAL complete cut-data isomorphism with its physical edge bijection;
no class count, fibre identity, bound or integration result is a field. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.SlotMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.CarrierRecords WP.V5.CutEdgeReindex WP.Critical
variable {n r k:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)(p:SlotPattern k)

/-- Complete source genus/cusp allocation, actual edge order and a rooted
whole-descriptor isomorphism. Both loop germs remain in the isomorphism. -/
def NominalMatching :=
  Σgen:Fin (Fintype.card (Vertex p))→ℕ,
  Σcusps:Fin n→Fin (Fintype.card (Vertex p)),
  Σe:Fin r≃Fin (Fintype.card p.Edge),
    {I:D.Isomorphism (edgePullback ((skeleton p).cutData gen cusps) e) |
      I.vertexEquiv c=root p}

end WP.V5.SlotMatching
