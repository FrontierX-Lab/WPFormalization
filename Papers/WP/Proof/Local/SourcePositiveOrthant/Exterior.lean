import Papers.WP.Proof.Local.SourcePositiveOrthant.Nominal

/-! The SAME actual signed root-I_f kernel across the original individually
labelled cusp maps. The exact multinomial includes n=0. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.SourceUnbox
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.SourceSlotRealization WP.Critical WP.V5.GlobalAllocation WP.V5.ExteriorSource WP.V5.Stage1.RootedClasses
open WP.V5.PatternKernel WP.V5.CutEdgeReindex WP.V5.GenuineChildCut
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

variable (T:MulticurveTopology.{u,v,w,z} G H)(g h0 a:ℕ)(hr:WP.Stable h0 (a+k))
open WP.V5.SourceLabels

include hF T in
/-- EVERY literal original exterior allocation has a genuine full positive
outer integral, equal to the original boxed one. The exact multinomial
is inherited from the true complete cusp-label sum, including n=0. -/
theorem actual_exterior_integral_unboxed
 (hg:WP.Stable g n)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(hLarge:WP.V5.NativeRootBudget.rootCap R j+2<g)
 (f:BorelWindowTest R j)(hBudget:2*h0+a+k≤WP.V5.NativeRootBudget.rootCap R j+2)
 (e:ExteriorAllocation p g n h0 a):
 let K:=fun x=>exteriorPhysicalKernel p F g h0 a hr e x R hR j hj f
 Integrable K positiveLengthMeasure ∧
 (∫x,K x ∂positiveLengthMeasure)=
   (∫x in physicalBox (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)),
     K x ∂positiveLengthMeasure):=by
 dsimp only
 let V:VertexAllocation p g n h0 a:=(exteriorAllocationEquiv p g n h0 a hr).symm e
 let lab:Type:={sigma:Fin n→Fin (Fintype.card (Vertex p)) //cutCuspHistogram sigma=vertexHistogram p g h0 a V}
 let ker(sigma:lab)(x:PositiveLengths (Fintype.card p.Edge)):=
   actualChildSignedFactor F ((skeleton p).cutData V.val.1 sigma.val)
     (label_stable p V.val.1 (vertexHistogram p g h0 a V) (vertexStable p g h0 a V) sigma)
     (root p) x.val (fun i=>(x.property i).le) R hR j hj f*∏i,x.val i
 let box:=physicalBox (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))
 have hEach(sigma:lab):Integrable (ker sigma) positiveLengthMeasure ∧
     (∫x,ker sigma x ∂positiveLengthMeasure)=(∫x in box,ker sigma x ∂positiveLengthMeasure):=by
   let z:=labelledToAssignments p g h0 a (⟨V,sigma⟩:LabelledVertexAllocation p g h0 a)
   have hB:2*h0+cutCuspHistogram z.val.val.2 (root p)+k≤WP.V5.NativeRootBudget.rootCap R j+2:=by
     rw [z.property]
     exact hBudget
   exact actual_nominal_integral_unboxed W0 S F hF T p g h0 hg R hR j hj hLarge f z.val hB
 have hPoint:(fun x:PositiveLengths (Fintype.card p.Edge)=>∑sigma:lab,ker sigma x)=
     (fun x=>exteriorPhysicalKernel p F g h0 a hr e x R hR j hj f):=by
   funext x
   unfold ker exteriorPhysicalKernel
   rw [←Finset.sum_mul]
   have h:=vertex_actual_eq_source_exterior p W0 S F hF g h0 a hr V x.val x.property R hR j hj f
   have he:(exteriorAllocationEquiv p g n h0 a hr) V=e:=
     (exteriorAllocationEquiv p g n h0 a hr).apply_symm_apply e
   rw [he] at h
   exact congrArg (fun q:ℝ=>q*∏i,x.val i) h
 have hFull:=integrable_finsetSum (Finset.univ:Finset lab) (fun sigma _=>(hEach sigma).1)
 refine ⟨hFull.congr (Filter.Eventually.of_forall (fun x=>congrFun hPoint x)),?_⟩
 rw [←hPoint,integral_finsetSum Finset.univ (fun sigma _=>(hEach sigma).1),
   integral_finsetSum Finset.univ (fun sigma _=>(hEach sigma).1.integrableOn)]
 apply Finset.sum_congr rfl
 intro sigma _
 exact (hEach sigma).2

end WP.V5.SourceUnbox
