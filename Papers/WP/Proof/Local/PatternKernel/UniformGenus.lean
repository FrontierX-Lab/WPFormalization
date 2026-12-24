import Papers.WP.Proof.Combinatorics.RootedGenus.Data
import Papers.WP.Proof.Local.SourceSlotRealization.Skeleton

/-! A single genus threshold for ALL bounded carrier roots and original
patterns. No exterior genus or cusp allocation is truncated. -/
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
namespace WP.V5.PatternKernel
open WP.External WP.V5.Local WP.V5.SourceSlotRealization WP.Critical
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.CarrierCut
variable {k:ℕ}(p:SlotPattern k)(h:Fin (Fintype.card (Vertex p))→ℕ)

theorem source_deficit_le_root_slots :
 genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)) {root p} h≤h (root p)+k := by
 have bal:=genusDeficit_balance (skeleton p) (skeleton_connected p) {root p} h
 simp only [Finset.sum_singleton] at bal
 have hr:Fintype.card p.Edge≤k:=by rw [p.edge_count];exact Nat.sub_le _ _
 have hq:0<Fintype.card (Vertex p):=Fintype.card_pos_iff.mpr ⟨Sum.inl ()⟩
 omega

theorem source_outside_count_le_slots :
 (Finset.univ\{root p}).card≤k := by
 have hc:Fintype.card (Vertex p)≤Fintype.card p.Edge+1:=
  connected_components_le (skeleton p).emptyCuspData (skeleton_connected p)
 have hr:Fintype.card p.Edge≤k:=by rw [p.edge_count];exact Nat.sub_le _ _
 have he:(Finset.univ\{root p}).card=Fintype.card (Vertex p)-1:=by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp only [Finset.card_univ,Finset.card_singleton,Fintype.card_fin]
 omega

/-- The same genus threshold precedes every original slot pattern and
all exterior allocations, using exactly the root W.2 complexity budget. -/
theorem uniform_source_genus_threshold (M a g:ℕ)
 (hBudget:2*h (root p)+a+k≤M+2)(hg:3*M+22≤g) :
 2*genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p)) {root p} h+
   (Finset.univ\{root p}).card+16≤g ∧ 2*h (root p)+k<g := by
 have hd:=source_deficit_le_root_slots p h
 have hc:=source_outside_count_le_slots p
 omega

end WP.V5.PatternKernel
