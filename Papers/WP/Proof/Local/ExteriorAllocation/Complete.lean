import Papers.WP.Proof.Local.ExteriorAllocation.Coefficients

/-! The SAME actual signed root-I_f kernel across the original individually
labelled cusp maps. The exact multinomial includes n=0. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.ExteriorSource
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.SourceSlotRealization WP.Critical WP.V5.GlobalAllocation
open WP.V5.Stage1.CutBoundary WP.V5.Stage1.SkeletonSeries WP.Task2.CoefficientsWindows WP.V5.Spectral
variable {n k:ℕ}(p:SlotPattern k)

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
   F a b st L hL R hR j hj f
     ((S.typeSource a b st).toOriginal L hL (toModuli rho))=
     WP.V5.ActualSignedFibre.signedFibre
       (WP.V5.ActualCutFibres.representedCoreGroup
         (W0.typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val))

variable (g h0 a:ℕ)(hr:WP.Stable h0 (a+k))

/-- The original individually-labelled cusp histogram attached to a full
vertex allocation, without bounding or discarding zero cusp entries. -/
def vertexHistogram (z:VertexAllocation p g n h0 a) : Fin (Fintype.card (Vertex p))→₀ℕ :=
 Finsupp.equivFunOnFinite.symm z.val.2

@[simp] theorem vertexHistogram_apply (z:VertexAllocation p g n h0 a)
 (v:Fin (Fintype.card (Vertex p))) : vertexHistogram p g h0 a z v=z.val.2 v := rfl

theorem vertexHistogram_sum (z:VertexAllocation p g n h0 a) :
 (vertexHistogram p g h0 a z).sum (fun _ m=>m)=n := by
 rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
 simpa only [vertexHistogram_apply] using z.property.2.2.2.1

theorem vertexStable (z:VertexAllocation p g n h0 a) :
 ∀v,WP.Stable (z.val.1 v) ((skeleton p).degree v+vertexHistogram p g h0 a z v) := by
 intro v
 simpa only [vertexHistogram_apply,Nat.add_comm] using z.property.2.2.2.2 v

/-- Literal original labelled-cusp WP kernel before the cusp-label sum. -/
def vertexActualLabelKernel (z:VertexAllocation p g n h0 a)
 (x:Fin (Fintype.card p.Edge)→ℝ)(hx:∀i,0<x i)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) : ℝ :=
 ∑sigma:{s:Fin n→Fin (Fintype.card (Vertex p)) //cutCuspHistogram s=vertexHistogram p g h0 a z},
   actualChildSignedFactor F ((skeleton p).cutData z.val.1 sigma.val)
     (label_stable p z.val.1 (vertexHistogram p g h0 a z) (vertexStable p g h0 a z) sigma)
     (root p) x (fun i=>(hx i).le) R hR j hj f

/-- The exact W.7 exterior term: no auxiliary vertex labels, no truncation
of natural genera, and the complete original factorial coefficient. -/
def sourceAllocationKernel (z:ExteriorAllocation p g n h0 a)
 (x:Fin (Fintype.card p.Edge)→ℝ)(hx:∀i,0<x i)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) : ℝ :=
 (n.factorial:ℝ)/(a.factorial*(∏b:Block p,((z.val.2 b).factorial:ℝ)))*
 (sourceWPIntegral F h0 a k hr (p.slotLengths (fun e=>x (edgeLab p e)))
   (fun i=>by rw [source_slot_length p (fun _=>0) (fun i:Fin 0=>Fin.elim0 i)];exact hx _)
   R hR j hj f*
   ∏b:Block p,wpVolume G (z.val.1 b) (z.val.2 b+b.val.card)
     (carrierBoundaryLengths (z.val.2 b)
       (fun i=>p.slotLengths (fun e=>x (edgeLab p e)) ((blockEnum p b i).val))))

include hF in
/-- SAME actual root I_f, original exterior genera/cusps and physical
boundary vectors, with the multinomial produced by the true label sum. -/
theorem vertex_actual_eq_source_exterior (z:VertexAllocation p g n h0 a)
 (x:Fin (Fintype.card p.Edge)→ℝ)(hx:∀i,0<x i)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
 vertexActualLabelKernel p F g h0 a z x hx R hR j hj f=
 sourceAllocationKernel p F g h0 a hr (exteriorAllocationEquiv p g n h0 a hr z) x hx R hR j hj f := by
 have h:=original_cusp_label_sum_blocks p z.val.1 (vertexHistogram p g h0 a z)
   (vertexStable p g h0 a z) W0 S F hF (vertexHistogram_sum p g h0 a z) x hx R hR j hj f
 simpa only [vertexActualLabelKernel,sourceAllocationKernel,exteriorAllocationEquiv,
   Equiv.coe_fn_mk,vertexHistogram_apply,z.property.1,z.property.2.1] using h

include hF in
/-- Genuine full finite reindexing of the actual original WP label sum to
ALL and ONLY source exterior allocations. Finiteness is derived, including
n=0; original block sets are never ordered or divided by a new b! factor. -/
theorem sum_actual_vertex_eq_source_exterior
 (x:Fin (Fintype.card p.Edge)→ℝ)(hx:∀i,0<x i)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
 let _ : Fintype (VertexAllocation p g n h0 a):=Fintype.ofFinite _
 let _ : Finite (ExteriorAllocation p g n h0 a):=finiteExteriorAllocation p g n h0 a hr
 let _ : Fintype (ExteriorAllocation p g n h0 a):=Fintype.ofFinite _
 (∑z:VertexAllocation p g n h0 a,vertexActualLabelKernel p F g h0 a z x hx R hR j hj f)=
 ∑z:ExteriorAllocation p g n h0 a,sourceAllocationKernel p F g h0 a hr z x hx R hR j hj f := by
 dsimp only
 let : Fintype (VertexAllocation p g n h0 a):=Fintype.ofFinite _
 let : Finite (ExteriorAllocation p g n h0 a):=finiteExteriorAllocation p g n h0 a hr
 let : Fintype (ExteriorAllocation p g n h0 a):=Fintype.ofFinite _
 calc
  _=∑z:VertexAllocation p g n h0 a,sourceAllocationKernel p F g h0 a hr
      (exteriorAllocationEquiv p g n h0 a hr z) x hx R hR j hj f:=by
    apply Finset.sum_congr rfl
    intro z _hz
    exact vertex_actual_eq_source_exterior p W0 S F hF g h0 a hr z x hx R hR j hj f
  _=_:=Equiv.sum_comp (exteriorAllocationEquiv p g n h0 a hr)
    (fun z=>sourceAllocationKernel p F g h0 a hr z x hx R hR j hj f)

end WP.V5.ExteriorSource
