import Papers.WP.Proof.Local.OriginalPatternCompleteKernel.Volume

/-! Every original labelled cusp map contributes its SAME actual WP product;
the full fibre cardinal is the source multinomial, including n=0. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical BigOperators
namespace WP.V5.PatternComplete
open WP.External WP.Critical WP.V5.Local WP.V5.SourceSlotRealization WP.V5.ExteriorSource
open WP.V5.Spectral WP.V5.GlobalAllocation WP.V5.RootFunctional
variable {k n:ℕ}(p:SlotPattern k){P:WP.PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
 (g h a:ℕ)(hr:WP.Stable h (a+k))(z:VertexAllocation p g n h a)

theorem vertex_histogram_volume_sum (y:WP.V5.GenuineChildCut.PositiveLengths (Fintype.card p.Edge)):
 (∑sigma:HistogramLabels p g n h a z,
   ((skeleton p).cutData z.val.1 sigma.val).volumeProduct G y.val)=
 wpVolume G h (a+k) (carrierBoundaryLengths a (p.slotLengths (fun e=>y.val (edgeLab p e))))*
   exteriorWeight (G:=G) p g h a ((exteriorAllocationEquiv p g n h a hr) z) y:=by
 let V:=wpVolume G h (a+k) (carrierBoundaryLengths a (p.slotLengths (fun e=>y.val (edgeLab p e))))*
   ∏b:Block p,wpVolume G (z.val.1 (outer p b)) (z.val.2 (outer p b)+b.val.card)
     (carrierBoundaryLengths (z.val.2 (outer p b))
       (fun i=>p.slotLengths (fun e=>y.val (edgeLab p e)) ((blockEnum p b i).val)))
 have hvol(sigma:HistogramLabels p g n h a z):
   ((skeleton p).cutData z.val.1 sigma.val).volumeProduct G y.val=V:=by
   have hist(v):cutCuspHistogram sigma.val v=z.val.2 v:=
     congrArg (fun q=>q v) sigma.property
   have st:∀v,WP.Stable (((skeleton p).cutData z.val.1 sigma.val).genus v)
     (((skeleton p).cutData z.val.1 sigma.val).boundaryCount v):=by
     intro v
     rw [CutSkeleton.boundaryCount_cuspHistogram,hist]
     exact z.property.2.2.2.2 v
   have he:=labelled_volume_product p G z.val.1 sigma.val y.val (fun i=>(y.property i).le) st
   erw [sigma.property] at he
   simp only [vertexHistogram_apply] at he
   erw [z.property.1,z.property.2.1] at he
   exact he
 have hc:(Fintype.card (HistogramLabels p g n h a z):ℝ)=
   (n.factorial:ℝ)/(∏v:Fin (Fintype.card (Vertex p)),((z.val.2 v).factorial:ℝ)):=by
   rw [Fintype.card_subtype]
   exact cutCuspLabels_card_real n _ (vertexHistogram p g h a z)
     (vertexHistogram_sum p g h a z)
 have hp:((z.val.2 (root p)).factorial:ℝ)*
   (∏b:Block p,((z.val.2 (outer p b)).factorial:ℝ))=
   ∏v:Fin (Fintype.card (Vertex p)),((z.val.2 v).factorial:ℝ):=by
   rw [←prod_outside_blocks p (fun v=>((z.val.2 v).factorial:ℝ))]
   exact Finset.mul_prod_erase Finset.univ (fun v=>((z.val.2 v).factorial:ℝ))
     (Finset.mem_univ (root p))
 rw [←hp,z.property.2.1] at hc
 simp only [hvol,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
 rw [hc]
 dsimp only [V,exteriorWeight,exteriorAllocationEquiv,Equiv.coe_fn_mk]
 ring

end WP.V5.PatternComplete
