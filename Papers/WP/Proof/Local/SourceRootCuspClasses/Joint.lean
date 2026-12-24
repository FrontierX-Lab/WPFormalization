import Papers.WP.Proof.Local.SourceRootCuspClasses.Pattern
import Papers.WP.Proof.Local.SourceRootTypes.Source
import Papers.WP.Proof.Local.SourceCompleteLabels.Producer

/-! Actual original signed WP cases with the literal full bounded root-type
sum. The original full orientation index and ordered-edge r! remain intact. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.RootCuspClass
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex WP.V5.PatternKernel
open WP.V5.SourceSlotRealization WP.Critical WP.V5.GenuineChildCut WP.V5.SignedCutIntegral
open WP.V5.NativeRootBudget WP.V5.RootType WP.V5.SourceLabels WP.V5.ExteriorSource
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)

/-- ONE and the SAME actual family supplies the original source mean AND
every source exterior term's genuine absolute outer integrability. Existing
family_ext proves equality of the two independently produced families; no
choice coherence, bound or source conclusion is added as a hypothesis. -/
theorem exists_actual_joint_source_family :
 ∃F:FibreFamily G,
   (∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
     (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
     (rho:MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
     F a b st L hL R hR j hj f
       ((S.typeSource a b st).toOriginal L hL (toModuli rho))=
       WP.V5.ActualSignedFibre.signedFibre
         (WP.V5.ActualCutFibres.representedCoreGroup
           (W0.typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val)) ∧
 (∀(T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)(hg:WP.Stable g n)
     (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(_hLarge:rootCap R j+2<g)(f:BorelWindowTest R j),
     (∀q:CutCase T g n R j,
       Integrable (typeExpandedCase F T g n R hR j hj f q) (caseMeasure T g n R j q)) ∧
     (∫X,WP.V5.OuterSigned.sourceSigned (A.model g n X) (hc g n X)
       (SB.regularity g n hg X) R j (extendWindowTest f.val) ∂wpProbability G g n)=
       (∑q:CutCase T g n R j,∫x,typeExpandedCase F T g n R hR j hj f q x
         ∂caseMeasure T g n R j q)/(cuspVolume G g n)) ∧
 (∀(_T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)(_hg:WP.Stable g n)
     (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(_hLarge:rootCap R j+2<g)(f:BorelWindowTest R j)
     (k:ℕ)(p:SlotPattern k)(h0 a:ℕ)(hr:WP.Stable h0 (a+k)),
     2*h0+a+k≤rootCap R j+2→
     ∀e:ExteriorAllocation p g n h0 a,
       Integrable (fun x=>exteriorPhysicalKernel p F g h0 a hr e x R hR j hj f)
         ((positiveLengthMeasure (r:=Fintype.card p.Edge)).restrict
           (physicalBox (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))))) := by
 obtain ⟨F,hF,hMean⟩:=WP.V5.RootType.exists_original_probability_root_type_cases W0 S
 obtain ⟨K,hK,hInt⟩:=WP.V5.SourceLabels.exists_actual_family_exterior_outer_integrable W0 S
 have he:K=F:=family_ext W0 S K F hK hF
 cases he
 exact ⟨F,hF,hMean,hInt⟩

end WP.V5.RootCuspClass
