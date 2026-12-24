import Papers.WP.Proof.Local.TwoCarrierTypedWPExpansion.Source
import Papers.WP.Proof.Local.TwoCarrierHistogram.Empty
import Papers.WP.Proof.Combinatorics.SkeletonSeries.Sides

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedEdges
open WP.External WP.Critical WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.SourceUnbox WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.FullJointMatching
open WP.V5.Stage1.PairFixedTypes

/-- The two ordered root types in literal genus/histogram coordinates. -/
def ExteriorTypes {k1 k2:ℕ}(p:SlotPattern (k1+k2))
    (h:Fin (Fintype.card (Vertex p)+1)→ℕ)(a:Fin (Fintype.card (Vertex p)+1)→₀ℕ)
    (tg ta:Fin 2→ℕ):Prop:=
  ∀i,h (selectedRoots p i)=tg i ∧ a (selectedRoots p i)=ta i

/-- In the empty-complement sector the two genera remain independent. -/
def EmptyTypes (h0 h1:ℕ)(a:Fin 2→₀ℕ)(tg ta:Fin 2→ℕ):Prop:=
  ∀i,(if i=0 then h0 else h1)=tg i ∧ a i=ta i

/-- Actual cut genus/cusp data equal these literal two coordinates,
independently of the ordering of the SAME physical edge array. -/
theorem exterior_matches {n r k1 k2:ℕ}(p:SlotPattern (k1+k2))
    (e:Fin r≃Fin (Fintype.card p.Edge))
    (h:Fin (Fintype.card (Vertex p)+1)→ℕ)
    (cs:Fin n→Fin (Fintype.card (Vertex p)+1))(tg ta:Fin 2→ℕ):
    Matches ((twoRootSkeleton p e).cutData h cs) (selectedRoots p) tg ta↔
      ExteriorTypes p h (cutCuspHistogram cs) tg ta:=by
  unfold Matches ExteriorTypes
  apply forall_congr'
  intro i
  rw [SkeletonSeries.cuspCount_histogram]
  rfl

/-- The actual no-exterior cut has exactly the two genuine root types. -/
theorem empty_matches {n r k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(he:p.blocks=∅)
    (e:Fin r≃Fin (Fintype.card (EmptyPair p)))(h0 h1:ℕ)(cs:Fin n→Fin 2)(tg ta:Fin 2→ℕ):
    Matches (@emptyNominalCut n r k1 k2 p he e h0 h1 cs) (fun i:Fin 2=>i) tg ta↔
      EmptyTypes h0 h1 (cutCuspHistogram cs) tg ta:=by
  unfold Matches EmptyTypes
  apply forall_congr'
  intro i
  change ((if i=0 then h0 else h1)=tg i ∧
    cuspCount ((emptySkeleton p he e).cutData (fun i=>if i=0 then h0 else h1) cs) i=ta i)↔_
  rw [SkeletonSeries.cuspCount_histogram]

end WP.V5.Stage1.PairTypedEdges
