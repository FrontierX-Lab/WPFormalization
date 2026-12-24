import Papers.WP.Proof.Local.TwoRootContraction.Exterior
import Papers.WP.Proof.Local.TwoRootFixedEdgeRigidity.Actual
import Papers.WP.Proof.Local.SourceRootTypes.Bounded

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped Classical BigOperators
namespace WP.V5.CuspPairCut
open WP.External WP.V5.ActualSlots WP.V5.SourceSlotRealization WP.V5.Local.CutSlot
open WP.V5.Stage1.TwoRootContraction WP.V5.CutSupport WP.V5.SlotQuotient

/-- The actual labelled cusp budget forces a third component outside
both selected roots; no positive-genus component is presumed. -/
theorem eligible_pair_outside_large_cusp {n r m:ℕ}(D:MulticurveCutData n r)
 (roots:Fin 2→Fin D.components)(he:WP.V5.Stage1.PairCutCover.Eligible D m roots)
 (hn:2*(m+2)<n):∃v:Fin D.components,v≠roots 0 ∧ v≠roots 1:=by
 by_contra hNo
 have hall(v:Fin D.components):v=roots 0 ∨v=roots 1:=by
  by_contra h
  exact hNo ⟨v,by tauto,by tauto⟩
 have h01:roots 0≠roots 1:=fun hh=>(by decide:(0:Fin 2)≠1) (he.1 hh)
 have hAll:(Finset.univ:Finset (Fin D.components))={roots 0,roots 1}:=by
  ext v
  simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
  exact hall v
 have hs:=sum_cuspCount D
 rw [hAll,Finset.sum_pair h01] at hs
 have hb0:=carrier_boundaryCount D (roots 0) (canonicalLab D (roots 0))
 have hb1:=carrier_boundaryCount D (roots 1) (canonicalLab D (roots 1))
 have h0:=he.2.1 0
 have h1:=he.2.1 1
 omega

/-- Both colours have a genuine exterior after the literal contraction. -/
theorem eligible_contracted_hasExterior_cusp {n r m:ℕ}(D:MulticurveCutData n r)
 (roots:Fin 2→Fin D.components)(he:WP.V5.Stage1.PairCutCover.Eligible D m roots)
 (hc:D.ConnectedWithin Finset.univ)(hn:2*(m+2)<n):
 HasExterior (contractedCut D (roots 0) (roots 1)
  (fun hh=>(by decide:(0:Fin 2)≠1) (he.1 hh)))
  (contractedRoot D (roots 0) (roots 1)
   (fun hh=>(by decide:(0:Fin 2)≠1) (he.1 hh))):=by
 obtain ⟨v,h0,h1⟩:=eligible_pair_outside_large_cusp D roots he hn
 exact contracted_hasExterior_of_outside D (roots 0) (roots 1) _ hc v h0 h1

/-- Actual third vertex supplies the full unrooted-index rigidity gate. -/
theorem eligible_pair_components_ge_three_cusp {n r m:ℕ}(D:MulticurveCutData n r)
 (roots:Fin 2→Fin D.components)(he:WP.V5.Stage1.PairCutCover.Eligible D m roots)
 (hn:2*(m+2)<n):3≤D.components:=by
 obtain ⟨v,h0,h1⟩:=eligible_pair_outside_large_cusp D roots he hn
 have h01:roots 0≠roots 1:=fun hh=>(by decide:(0:Fin 2)≠1) (he.1 hh)
 have hc:({roots 0,roots 1,v}:Finset (Fin D.components)).card=3:=by
  simp [h01,h0.symm,h1.symm]
 have hh:=Finset.card_le_univ ({roots 0,roots 1,v}:Finset (Fin D.components))
 simpa only [hc,Fintype.card_fin] using hh

end WP.V5.CuspPairCut
