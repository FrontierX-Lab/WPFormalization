import Papers.WP.Proof.Local.GlobalPatternEdges.Complete
import Papers.WP.Proof.Local.PatternKernel.Source

/-! Exact SAME-G orbifold WP probability normalization of the original
signed nonannular source mean. No extra volume or area normalization field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.GlobalEdges
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.PatternKernel WP.V5.SignedCutIntegral WP.V5.NativeRootBudget
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}

/-- Pure total-mass normalization of the SAME geometric WP measure. -/
theorem actual_wp_probability_integral (g n:ℕ)(f:G.Moduli g n (fun _=>0)→ℝ) :
 (∫X,f X ∂wpProbability G g n)=(cuspVolume G g n)⁻¹*
   (∫X,f X ∂G.wpMeasure g n (fun _=>0)) := by
 rw [wpProbability,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
 rfl

variable {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)

/-- ONE actual family gives the original probability expectation with
1/V_g,n and all source patterns/matches. The exceptions of the ordinary
cut law are discharged by the SAME uniform large-genus source condition. -/
theorem exists_original_probability_all_pattern_cases :
 ∃F:FibreFamily G,
   (∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
     (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
     (rho:MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
     F a b st L hL R hR j hj f
       ((S.typeSource a b st).toOriginal L hL (toModuli rho))=
       WP.V5.ActualSignedFibre.signedFibre
         (WP.V5.ActualCutFibres.representedCoreGroup
           (W0.typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val)) ∧
   ∀(T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)(hg:WP.Stable g n)
     (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(hLarge:rootCap R j+2<g)(f:BorelWindowTest R j),
     (∀q:CutCase T g n R j,
       Integrable (fullPatternCase F T g n R hR j hj hLarge f q) (caseMeasure T g n R j q)) ∧
     (∫X,WP.V5.OuterSigned.sourceSigned (A.model g n X) (hc g n X)
       (SB.regularity g n hg X) R j (extendWindowTest f.val) ∂wpProbability G g n)=
       (∑q:CutCase T g n R j,∫x,fullPatternCase F T g n R hR j hj hLarge f q x
         ∂caseMeasure T g n R j q)/(cuspVolume G g n) := by
 obtain ⟨F,hRep,hLaw⟩:=exists_original_signed_wp_all_pattern_cases W0 S
 refine ⟨F,hRep,?_⟩
 intro T g n hg R hR j hj hLarge f
 have h11:(g,n)≠(1,1):=by
   intro h
   have he:=congrArg Prod.fst h
   dsimp only at he
   omega
 have h20:(g,n)≠(2,0):=by
   intro h
   have he:=congrArg Prod.fst h
   dsimp only at he
   omega
 have h:=hLaw T g n hg h11 h20 R hR j hj hLarge f
 refine ⟨h.1,?_⟩
 rw [actual_wp_probability_integral,h.2,div_eq_mul_inv,mul_comm]

end WP.V5.GlobalEdges
