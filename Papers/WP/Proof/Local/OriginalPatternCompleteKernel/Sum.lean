import Papers.WP.Proof.Local.OriginalPatternCompleteKernel.Histogram

/-! Complete original volume kernel and source Block-p sum: every genus and
original cusp label map is accounted for exactly once. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical BigOperators
namespace WP.V5.PatternComplete
open WP.External WP.Critical WP.V5.Local WP.V5.SourceSlotRealization WP.V5.ExteriorSource
open WP.V5.Stage1.RootedGenus WP.V5.Spectral WP.V5.RootFunctional
variable {k:ℕ}(p:SlotPattern k)(g n h a:ℕ)

instance actualLabelsFinite:Finite (ActualLabels p g n h a):=by
 unfold ActualLabels GenusIndex
 infer_instance

/-- Exact finite signed reindex for ANY real function of actual genus and
original cusp label maps. This is independent of geometry/asymptotics. -/
theorem actual_labels_sum_eq_vertex_fibres
 (f:(Fin (Fintype.card (Vertex p))→ℕ)→(Fin n→Fin (Fintype.card (Vertex p)))→ℝ):
 let _ : Fintype (ActualLabels p g n h a):=Fintype.ofFinite _
 let _ : Fintype (VertexAllocation p g n h a):=Fintype.ofFinite _
 (∑z:ActualLabels p g n h a,f z.val.1.val z.val.2)=
   ∑z:VertexAllocation p g n h a,∑sigma:HistogramLabels p g n h a z,f z.val.1 sigma.val:=by
 dsimp only
 let _ : Fintype (ActualLabels p g n h a):=Fintype.ofFinite _
 let _ : Fintype (VertexAllocation p g n h a):=Fintype.ofFinite _
 calc
  _=∑u:(Σz:VertexAllocation p g n h a,HistogramLabels p g n h a z),
     f (labelsMap p g n h a u).val.1.val (labelsMap p g n h a u).val.2:=
       (Equiv.sum_comp (vertex_label_equiv p g n h a) _).symm
  _=_:=by rw [Fintype.sum_sigma];rfl

/-- The literal complete finite Euler genus sum with every original cusp
label map is the same actual labelled family. -/
theorem complete_sum_eq_actual_labels
 (f:(Fin (Fintype.card (Vertex p))→ℕ)→(Fin n→Fin (Fintype.card (Vertex p)))→ℝ):
 let _ : Fintype (ActualLabels p g n h a):=Fintype.ofFinite _
 (∑gen∈completeGenusFamily (Fintype.card p.Edge) {root p} (fun _=>h) g,
   ∑sigma:Fin n→Fin (Fintype.card (Vertex p)),
     if cutCuspHistogram sigma (root p)=a ∧
       (∀v,WP.Stable (gen v) ((skeleton p).degree v+cutCuspHistogram sigma v))
     then f gen sigma else 0)=
   ∑z:ActualLabels p g n h a,f z.val.1.val z.val.2:=by
 dsimp only
 let _ : Fintype (ActualLabels p g n h a):=Fintype.ofFinite _
 let cond:=fun z:GenusIndex p g h×(Fin n→Fin (Fintype.card (Vertex p)))=>
   cutCuspHistogram z.2 (root p)=a ∧
     ∀v,WP.Stable (z.1.val v) ((skeleton p).degree v+cutCuspHistogram z.2 v)
 have hs:(∑z:ActualLabels p g n h a,f z.val.1.val z.val.2)=
   ∑z∈Finset.univ.filter cond,f z.1.val z.2:=by
   apply Finset.sum_bij (fun z _=>z.val)
   · intro z _
     exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.property⟩
   · intro z _ w _ he
     exact Subtype.ext he
   · intro z hz
     exact ⟨⟨z,(Finset.mem_filter.mp hz).2⟩,Finset.mem_univ _,rfl⟩
   · intro z _
     rfl
 rw [Finset.sum_filter] at hs
 rw [hs,Fintype.sum_prod_type]
 exact (Finset.sum_coe_sort _ (fun gen=>
   ∑sigma:Fin n→Fin (Fintype.card (Vertex p)),
     if cutCuspHistogram sigma (root p)=a ∧
       (∀v,WP.Stable (gen v) ((skeleton p).degree v+cutCuspHistogram sigma v))
     then f gen sigma else 0)).symm

/-- Every original stable genus and individually-labelled cusp assignment
contributes exactly the full source multinomial and SAME-G root/exterior
volumes. This is the literal complete kernel, not a dummy coefficient model. -/
theorem complete_original_volume_kernel
 {P:WP.PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)(hr:WP.Stable h (a+k))
 (y:WP.V5.GenuineChildCut.PositiveLengths (Fintype.card p.Edge)):
 let _ : Finite (ExteriorAllocation p g n h a):=finiteExteriorAllocation p g n h a hr
 let _ : Fintype (ExteriorAllocation p g n h a):=Fintype.ofFinite _
 (∑gen∈completeGenusFamily (Fintype.card p.Edge) {root p} (fun _=>h) g,
   ∑sigma:Fin n→Fin (Fintype.card (Vertex p)),
     if cutCuspHistogram sigma (root p)=a ∧
       (∀v,WP.Stable (gen v) ((skeleton p).degree v+cutCuspHistogram sigma v))
     then ((skeleton p).cutData gen sigma).volumeProduct G y.val else 0)=
   ∑E:ExteriorAllocation p g n h a,
     wpVolume G h (a+k) (carrierBoundaryLengths a (p.slotLengths (fun e=>y.val (edgeLab p e))))*
       exteriorWeight (G:=G) p g h a E y:=by
 dsimp only
 let _ : Finite (ExteriorAllocation p g n h a):=finiteExteriorAllocation p g n h a hr
 let _ : Fintype (ExteriorAllocation p g n h a):=Fintype.ofFinite _
 let _ : Fintype (ActualLabels p g n h a):=Fintype.ofFinite _
 let _ : Fintype (VertexAllocation p g n h a):=Fintype.ofFinite _
 calc
  _=∑z:ActualLabels p g n h a,
      ((skeleton p).cutData z.val.1.val z.val.2).volumeProduct G y.val:=
    complete_sum_eq_actual_labels p g n h a
      (fun gen sigma=>((skeleton p).cutData gen sigma).volumeProduct G y.val)
  _=∑z:VertexAllocation p g n h a,∑sigma:HistogramLabels p g n h a z,
      ((skeleton p).cutData z.val.1 sigma.val).volumeProduct G y.val:=
    actual_labels_sum_eq_vertex_fibres p g n h a
      (fun gen sigma=>((skeleton p).cutData gen sigma).volumeProduct G y.val)
  _=∑z:VertexAllocation p g n h a,
     wpVolume G h (a+k) (carrierBoundaryLengths a (p.slotLengths (fun e=>y.val (edgeLab p e))))*
       exteriorWeight (G:=G) p g h a ((exteriorAllocationEquiv p g n h a hr) z) y:=by
       apply Finset.sum_congr rfl
       intro z _
       exact vertex_histogram_volume_sum p G g h a hr z y
  _=_:=Equiv.sum_comp (exteriorAllocationEquiv p g n h a hr)
    (fun E:ExteriorAllocation p g n h a=>
      wpVolume G h (a+k) (carrierBoundaryLengths a (p.slotLengths (fun e=>y.val (edgeLab p e))))*
        exteriorWeight (G:=G) p g h a E y)

end WP.V5.PatternComplete
