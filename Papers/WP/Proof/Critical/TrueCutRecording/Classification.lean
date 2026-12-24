import Papers.WP.Proof.Critical.TrueCutRecording.Finite
import Papers.WP.Proof.Critical.CutBoundedComponentClassification
import Papers.WP.Proof.Critical.ActualRecording.PoolFinite

/-! OWN source reduction on the TRUE cut descriptor: an actual bad root
has bounded true end type and gives the original bad-or-marked alternatives.
This is deterministic; no cusp regime or probabilistic error is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
universe u v
namespace WP.V5.Stage1.TrueCutRecording
open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicCusps WP.Critical
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface)) {n r K : ℕ}
  (β : Fin n ≃ ParabolicCuspClass l.group) {W C : ℝ}

/-- The SAME true cut gives a named finite graph shape and marked root.
The old generic MarkedShape owner is reused, including its proved bound
sum_{1<=q<=r+1} q^(2r+1), independent of ambient g,n and geometry. -/
def markedShape (a : Record B hc l β r W C) : GlobalRecording.MarkedShape r := by
  let D:=descriptor B hc l β a.1
  have hq:=WP.V5.Stage1.CarrierCut.connected_components_le D (descriptor_connected B hc l β a.1)
  have hp:=CutGraphData.components_pos_of_connected D (descriptor_connected B hc l β a.1)
  exact ⟨⟨⟨D.components,by omega⟩,hp⟩,CutGraphData.actualSkeleton D,a.2.val⟩

theorem root_complexity_le (σ : Window B r W) (c : BadRoot B hc l β σ C) :
    complexity ((descriptor B hc l β σ).genus c.val)
      ((descriptor B hc l β σ).boundaryCount c.val)≤Nat.ceil C := by
  have he:=OriginalMarkedCut.pieceAt_negativeEuler B hc l (nativeTuple B hc l σ)
    (nativeTuple_injective B hc l σ) (nativeTuple_simple B hc l σ)
    (nativeTuple_disjoint B hc l σ) β c.val
  change (piece B hc l β σ c.val).model.negativeEuler=
    complexity ((descriptor B hc l β σ).genus c.val)
      ((descriptor B hc l β σ).boundaryCount c.val) at he
  have h:=c.property.1
  rw [he] at h
  exact_mod_cast h.trans (Nat.le_ceil C)

/-- Exact true genus/cusp/formal-side budget; loop sides count separately. -/
theorem root_end_type_budget (σ : Window B r W) (c : BadRoot B hc l β σ C) :
    2*(descriptor B hc l β σ).genus c.val+
      CutGraphData.cuspCount (descriptor B hc l β σ) c.val+
      CutGraphData.degree (descriptor B hc l β σ) c.val≤Nat.ceil C+2 := by
  have h:=root_complexity_le B hc l β σ c
  have hs:=OriginalMarkedCut.cut_stable B hc l (nativeTuple B hc l σ)
    (nativeTuple_injective B hc l σ) (nativeTuple_simple B hc l σ)
    (nativeTuple_disjoint B hc l σ) β c.val
  rw [CutGraphData.boundaryCount_eq] at h hs
  unfold Stable complexity at *
  omega

/-- The genuine selected bad root either lies in a nonleading global
partition, or marks a planar one-sided vertex carrying at least three
ORIGINAL cusp labels. The latter is retained rather than discarded at
positive density. The extra genus bound is purely this classification's
eventual threshold, not a replacement for the original geometric cutoff. -/
theorem pool_record_bad_or_marked (hcusps : B.cusps=n) (hboundary : B.boundaries=0)
    (a : Pool B hc l β K W C) (hg : K+Nat.ceil C+3≤B.genus) :
    let D:=descriptor B hc l β a.2.1
    (CutGraphData.baseStableCount D≠1 ∨ CutGraphData.twoCount D≠0) ∨
      CutDataHasMarkedPartition D (CutGraphData.oneCount D)
        (CutGraphData.twoCount D) (CutGraphData.baseStableCount D) := by
  apply CutGraphData.bounded_component_canonical_bad_or_marked
    (descriptor B hc l β a.2.1) a.1.property
    (descriptor_connected B hc l β a.2.1)
    (OriginalMarkedCut.cut_stable B hc l (nativeTuple B hc l a.2.1)
      (nativeTuple_injective B hc l a.2.1) (nativeTuple_simple B hc l a.2.1)
      (nativeTuple_disjoint B hc l a.2.1) β)
    (OriginalMarkedCut.cut_euler B hc l (nativeTuple B hc l a.2.1)
      (nativeTuple_injective B hc l a.2.1) (nativeTuple_simple B hc l a.2.1)
      (nativeTuple_disjoint B hc l a.2.1) β hcusps hboundary)
    (by have hr:=a.1.val.isLt;omega) a.2.2.val
    (root_complexity_le B hc l β a.2.1 a.2.2) a.2.2.property.2

end WP.V5.Stage1.TrueCutRecording
