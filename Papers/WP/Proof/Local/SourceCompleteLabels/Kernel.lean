import Papers.WP.Proof.Local.SourceCompleteLabels.Assignments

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
namespace WP.V5.SourceLabels
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.SourceSlotRealization WP.Critical WP.V5.GlobalAllocation WP.V5.ExteriorSource WP.V5.Stage1.RootedClasses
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

/-- The SAME original full-vertex WP factor on a complete source
assignment with its actual individually-labelled cusp map. -/
def assignmentKernel (z:RootCuspAssignments p g h0 a (n:=n))
 (x:Fin (Fintype.card p.Edge)→ℝ)(hx:∀i,0<x i)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) : ℝ :=
 actualChildSignedFactor F ((skeleton p).cutData z.val.val.1 z.val.val.2)
   (Finset.mem_filter.mp z.val.property).2 (root p) x (fun i=>(hx i).le) R hR j hj f

/-- Original complete assignments are regrouped by their COMPUTED cusp
histogram. Every actual cusp map occurs once, with its own genus function. -/
theorem root_assignments_sum_eq_vertex_histograms
 (x:Fin (Fintype.card p.Edge)→ℝ)(hx:∀i,0<x i)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
 let _ : Fintype (VertexAllocation p g n h0 a):=Fintype.ofFinite _
 (∑z:RootCuspAssignments p g h0 a (n:=n),assignmentKernel p F g h0 a z x hx R hR j hj f)=
 ∑z:VertexAllocation p g n h0 a,vertexActualLabelKernel p F g h0 a z x hx R hR j hj f := by
 dsimp only
 let : Fintype (VertexAllocation p g n h0 a):=Fintype.ofFinite _
 let : Fintype (LabelledVertexAllocation p g h0 a (n:=n)):=inferInstanceAs (Fintype (Σz:VertexAllocation p g n h0 a,
   {sigma:Fin n→Fin (Fintype.card (Vertex p)) //cutCuspHistogram sigma=vertexHistogram p g h0 a z}))
 rw [←Equiv.sum_comp (labelledAssignmentEquiv p g h0 a)
   (fun z=>assignmentKernel p F g h0 a z x hx R hR j hj f)]
 change (∑z:Σz:VertexAllocation p g n h0 a,
   {sigma:Fin n→Fin (Fintype.card (Vertex p)) //cutCuspHistogram sigma=vertexHistogram p g h0 a z},
   assignmentKernel p F g h0 a (labelledAssignmentEquiv p g h0 a z) x hx R hR j hj f)=_
 rw [Fintype.sum_sigma]
 apply Finset.sum_congr rfl
 intro z _hz
 apply Finset.sum_congr rfl
 intro sigma _hsigma
 rfl

include hF in
/-- Exact original complete genus/cusp-map sum equals the source W.7
exterior genus/cusp sum with its true multinomial and SAME actual I_f. -/
theorem actual_complete_assignment_sum_source_exterior
 (x:Fin (Fintype.card p.Edge)→ℝ)(hx:∀i,0<x i)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
 let _ : Finite (ExteriorAllocation p g n h0 a):=finiteExteriorAllocation p g n h0 a hr
 let _ : Fintype (ExteriorAllocation p g n h0 a):=Fintype.ofFinite _
 (∑z:RootCuspAssignments p g h0 a (n:=n),assignmentKernel p F g h0 a z x hx R hR j hj f)=
 ∑z:ExteriorAllocation p g n h0 a,sourceAllocationKernel p F g h0 a hr z x hx R hR j hj f := by
 dsimp only
 let : Fintype (VertexAllocation p g n h0 a):=Fintype.ofFinite _
 let : Finite (ExteriorAllocation p g n h0 a):=finiteExteriorAllocation p g n h0 a hr
 let : Fintype (ExteriorAllocation p g n h0 a):=Fintype.ofFinite _
 rw [root_assignments_sum_eq_vertex_histograms p F g h0 a x hx R hR j hj f]
 exact sum_actual_vertex_eq_source_exterior p W0 S F hF g h0 a hr x hx R hR j hj f

end WP.V5.SourceLabels
