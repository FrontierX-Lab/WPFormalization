import Papers.WP.Proof.Local.OriginalPatternCompleteKernel.Labels

/-! SAME actual full-orbifold WP product, at literal source physical slots,
for every original labelled allocation. No I_f is replaced by a model. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical BigOperators
namespace WP.V5.PatternComplete
open WP.External WP.Critical WP.V5.Local WP.V5.SourceSlotRealization WP.V5.ExteriorSource
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.CutBoundary WP.V5.Local.CutSlot WP.V5.Spectral
open WP.V5.BoundaryRelabelProposal.Actual WP.V5.GlobalAllocation WP.V5.RootFunctional
variable {k n:ℕ}(p:SlotPattern k){P:WP.PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
 (gen:Fin (Fintype.card (Vertex p))→ℕ)(sigma:Fin n→Fin (Fintype.card (Vertex p)))
local notation "D"=>CutSkeleton.cutData (skeleton p) gen sigma

theorem source_root_volume (x:Fin (Fintype.card p.Edge)→ℝ)(hx:∀i,0≤x i)
 (st:WP.Stable ((D).genus (root p)) ((D).boundaryCount (root p))):
 wpVolume G ((D).genus (root p)) ((D).boundaryCount (root p)) ((D).boundaryLengths x (root p))=
 wpVolume G (gen (root p)) (cutCuspHistogram sigma (root p)+k)
   (carrierBoundaryLengths (cutCuspHistogram sigma (root p))
     (p.slotLengths (fun e=>x (edgeLab p e)))):=by
 have hc:cuspCount D (root p)=cutCuspHistogram sigma (root p):=by
   rw [cuspCount_eq,←cutCuspHistogram_eq_card]
   rfl
 have he:=actual_wp_volume_reindex P G ((D).genus (root p)) _ _ ((D).boundaryLengths x (root p))
   (cuspFirstOrdering D (root p) (labData p gen sigma)) st
   (actual_boundary_lengths_nonneg D (root p) x hx)
 rw [boundary_lengths_cusp_first,hc] at he
 have hv:(fun i=>x (edgeOf D (root p) (labData p gen sigma) i))=
   p.slotLengths (fun e=>x (edgeLab p e)):=by
   funext i
   exact (source_slot_length p gen sigma x i).symm
 rw [hv] at he
 exact he.symm

theorem labelled_volume_product (x:Fin (Fintype.card p.Edge)→ℝ)(hx:∀i,0≤x i)
 (st:∀v,WP.Stable ((D).genus v) ((D).boundaryCount v)):
 (D).volumeProduct G x=
 wpVolume G (gen (root p)) (cutCuspHistogram sigma (root p)+k)
   (carrierBoundaryLengths (cutCuspHistogram sigma (root p)) (p.slotLengths (fun e=>x (edgeLab p e))))*
 ∏b:Block p,wpVolume G (gen (outer p b)) (cutCuspHistogram sigma (outer p b)+b.val.card)
   (carrierBoundaryLengths (cutCuspHistogram sigma (outer p b))
     (fun i=>p.slotLengths (fun e=>x (edgeLab p e)) ((blockEnum p b i).val))):=by
 unfold MulticurveCutData.volumeProduct
 have he:(wpVolume G ((D).genus (root p)) ((D).boundaryCount (root p)) ((D).boundaryLengths x (root p)))*
     (∏v∈Finset.univ.erase (root p),wpVolume G ((D).genus v) ((D).boundaryCount v) ((D).boundaryLengths x v))=
     ∏v:Fin (Fintype.card (Vertex p)),wpVolume G ((D).genus v) ((D).boundaryCount v) ((D).boundaryLengths x v):=
   Finset.mul_prod_erase (Finset.univ:Finset (Fin (Fintype.card (Vertex p))))
     (fun v=>wpVolume G ((D).genus v) ((D).boundaryCount v) ((D).boundaryLengths x v))
     (Finset.mem_univ (root p))
 erw [←he]
 rw [source_root_volume p G gen sigma x hx (st (root p)),prod_outside_blocks p]
 congr 1
 apply Finset.prod_congr rfl
 intro b _
 have hc:cuspCount D (outer p b)=cutCuspHistogram sigma (outer p b):=by
   rw [cuspCount_eq,←cutCuspHistogram_eq_card]
   rfl
 have he:=exterior_volume p gen sigma b G x hx (st (outer p b))
 rw [hc] at he
 exact he

end WP.V5.PatternComplete
