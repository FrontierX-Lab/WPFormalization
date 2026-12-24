import Papers.WP.Proof.Local.SourceRootTypes.Cases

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
namespace WP.V5.RootType
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex WP.V5.PatternKernel
open WP.V5.SourceSlotRealization WP.Critical WP.V5.GenuineChildCut WP.V5.SignedCutIntegral
open WP.V5.NativeRootBudget
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)

/-- The actual original nonannular signed WP mean, with its complete
bounded source root-type sum. No new measure/integrability/result field;
ONE actual family is produced before ALL tests, n and nominal allocations. -/
theorem exists_original_probability_root_type_cases :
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
     (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(_hLarge:rootCap R j+2<g)(f:BorelWindowTest R j),
     (∀q:CutCase T g n R j,
       Integrable (typeExpandedCase F T g n R hR j hj f q) (caseMeasure T g n R j q)) ∧
     (∫X,WP.V5.OuterSigned.sourceSigned (A.model g n X) (hc g n X)
       (SB.regularity g n hg X) R j (extendWindowTest f.val) ∂wpProbability G g n)=
       (∑q:CutCase T g n R j,∫x,typeExpandedCase F T g n R hR j hj f q x
         ∂caseMeasure T g n R j q)/(cuspVolume G g n) := by
 obtain ⟨F,hRep,hLaw⟩:=WP.V5.GlobalEdges.exists_original_probability_all_pattern_cases W0 S
 refine ⟨F,hRep,?_⟩
 intro T g n hg R hR j hj hLarge f
 have h:=hLaw T g n hg R hR j hj hLarge f
 have he(q:CutCase T g n R j):typeExpandedCase F T g n R hR j hj f q=
     fullPatternCase F T g n R hR j hj hLarge f q:=by
   funext x
   exact (typeExpandedCase_eq_caseSigned F T g n R hR j hj hLarge f q x).trans
     (fullPatternCase_eq_actual F T g n R hR j hj hLarge W0 S hRep f q x).symm
 refine ⟨?_,?_⟩
 · intro q
   rw [he]
   exact h.1 q
 · have hs:(∑q:CutCase T g n R j,∫x,fullPatternCase F T g n R hR j hj hLarge f q x
       ∂caseMeasure T g n R j q)=
       ∑q:CutCase T g n R j,∫x,typeExpandedCase F T g n R hR j hj f q x
         ∂caseMeasure T g n R j q:=by
     apply Finset.sum_congr rfl
     intro q _hq
     rw [he]
   exact h.2.trans (congrArg (fun v:ℝ=>v/cuspVolume G g n) hs)

end WP.V5.RootType
