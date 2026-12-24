import Papers.WP.Proof.Local.SourceRootTypes.Bounded

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators Classical
namespace WP.V5.CuspRootExpansion
open WP.External WP.V5.ActualSlots WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.SlotQuotient WP.V5.CutSupport

/-- A genuine connected star root carrying fewer than ALL original cusp
labels has an actual exterior physical halfside. -/
theorem exterior_of_large_cusp {n r k:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)
 (lab:Fin k≃CarrierSide D c)(hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c)
 (hConnected:D.ConnectedWithin Finset.univ)(hCusp:cuspCount D c<n):
 ∃i:Fin k,oppositeVertex D c lab i≠c:=by
 have hv:∃v:Fin D.components,v≠c:=by
  by_contra hn
  have hall:∀v:Fin D.components,v=c:=by
   intro v
   by_contra he
   exact hn ⟨v,he⟩
  have hsingle:(Finset.univ:Finset (Fin D.components))={c}:=by
   ext v
   simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
   exact hall v
  have hs:=sum_cuspCount D
  rw [hsingle,Finset.sum_singleton] at hs
  omega
 obtain ⟨v,hv⟩:=hv
 obtain ⟨i,hi⟩:=outside_slot_exists D c lab hStar hConnected v hv
 exact ⟨i,fun h=>hv (hi.symm.trans h)⟩

/-- The actual source root complexity budget and n>M+2 PRODUCE an
exterior, for every ambient genus including zero. -/
theorem legitimate_cusp_exterior {n r:ℕ}(D:MulticurveCutData n r)(M:ℕ)
 (hConnected:D.ConnectedWithin Finset.univ)(hn:M+2<n)
 (c:Fin D.components)(hc:legitimateRoot D M c):HasExterior D c:=by
 have hb:=carrier_boundaryCount D c (canonicalLab D c)
 have hCusp:cuspCount D c<n:=by have hh:=hc.2;omega
 exact exterior_of_lab D c (canonicalLab D c)
  (exterior_of_large_cusp D c (canonicalLab D c) hc.1 hConnected hCusp)

end WP.V5.CuspRootExpansion
