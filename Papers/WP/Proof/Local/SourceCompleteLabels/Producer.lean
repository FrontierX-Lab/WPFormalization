import Papers.WP.Proof.Local.SourceCompleteLabels.Integrability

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
namespace WP.V5.SourceLabels
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.SourceSlotRealization WP.Critical WP.V5.GlobalAllocation WP.V5.ExteriorSource WP.V5.Stage1.RootedClasses
open WP.V5.PatternKernel WP.V5.CutEdgeReindex WP.V5.GenuineChildCut WP.V5.NativeRootBudget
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

/-- ONE actual source family before ALL tests supplies every original
exterior-allocation term's absolute outer WP integrability. The independently
proved nominal producer is invoked internally; no desired integral/bound
hypothesis remains. All original n, including zero, are retained. -/
theorem exists_actual_family_exterior_outer_integrable :
 ∃F:FibreFamily G,
   (∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
     (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
     (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
     F g n st L hL R hR j hj f
       ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
       WP.V5.ActualSignedFibre.signedFibre
         (WP.V5.ActualCutFibres.representedCoreGroup
           (W0.typeData g n st).referencePeripheral L rho) R j (extendWindowTest f.val)) ∧
   ∀(_T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)(_hg:WP.Stable g n)
     (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(_hLarge:rootCap R j+2<g)(f:BorelWindowTest R j)
     (k:ℕ)(p:SlotPattern k)(h0 a:ℕ)(hr:WP.Stable h0 (a+k)),
     2*h0+a+k≤rootCap R j+2→
     ∀e:ExteriorAllocation p g n h0 a,
       Integrable (fun x=>exteriorPhysicalKernel p F g h0 a hr e x R hR j hj f)
         ((positiveLengthMeasure (r:=Fintype.card p.Edge)).restrict
           (physicalBox (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)))) := by
 obtain ⟨F,hRep,hInt⟩:=WP.V5.GlobalEdges.exists_actual_family_nominal_outer_integrable W0 S
 refine ⟨F,hRep,?_⟩
 intro T g n hg R hR j hj hLarge f k p h0 a hr hBudget e
 have h11:(g,n)≠(1,1):=by intro h;have:=congrArg Prod.fst h;omega
 have h20:(g,n)≠(2,0):=by intro h;have:=congrArg Prod.fst h;omega
 exact source_exterior_integrable_of_nominal p W0 S F hRep g h0 a hr
   (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) R hR j hj f (rootCap R j) hBudget
   (fun z hB=>hInt T g n hg h11 h20 R hR j hj hLarge f k p h0 z hB) e

end WP.V5.SourceLabels
