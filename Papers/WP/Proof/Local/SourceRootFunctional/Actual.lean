import Papers.WP.Proof.Local.SourceRootFunctional.InnerFormula
import Papers.WP.Proof.Local.SourceRootFunctional.Source

/-! Source-facing literal W.7: SAME original signed expectation; root I_f,
physical Jacobian and all Euler genus/cusp terms/parent V are arranged
exactly as in the source integral. No integrability premise or chosen
Fricke/label DATA appears in the final public statement. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.RootFunctional
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.NativeRootBudget WP.V5.ExteriorSource
open WP.V5.SourceUnbox
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)

/-- Source-facing actual W.7 formula with the FULL source pattern range,
all physical positive lengths, exact 1/k!, complete genus/cusp allocations
and actual probability normalization. The empty allocation branch is
separately certified by no_empty_allocation under the SAME uniform budget. -/
theorem exists_original_probability_literal_W7:
 ∃F:FibreFamily G,
   (∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
     (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
     (rho:MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
     F a b st L hL R hR j hj f
       ((S.typeSource a b st).toOriginal L hL (toModuli rho))=
       WP.V5.ActualSignedFibre.signedFibre
         (WP.V5.ActualCutFibres.representedCoreGroup
           (W0.typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val)) ∧
   ∀(_T:MulticurveTopology.{u,v,w,z} G H)(g n:ℕ)(hg:WP.Stable g n)
     (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(_hLarge:rootCap R j+2<g)(f:BorelWindowTest R j),
     ((∫X,WP.V5.OuterSigned.sourceSigned (A.model g n X) (hc g n X)
       (SB.regularity g n hg X) R j (extendWindowTest f.val) ∂wpProbability G g n)=
       literalFullFormula F g n R hR j hj f) ∧
     (∀(k:ℕ)(p:SlotPattern k)(h0 a:ℕ)(hr:WP.Stable h0 (a+k)),
       2*h0+a+k≤rootCap R j+2→∀E:ExteriorAllocation p g n h0 a,
         Integrable (fun y=>WP.V5.SourceLabels.exteriorPhysicalKernel p F g h0 a hr E y R hR j hj f)
           positiveLengthMeasure) ∧
     ∀(k:ℕ)(p:FullSlotPattern k)(h0 a:ℕ),
       2*h0+a+k≤rootCap R j+2→p.blocks=∅→
       ∀gen cusps:{b//b∈p.blocks}→ℕ,¬p.Admissible g n h0 a gen cusps:=by
 obtain ⟨F,hRep,hMean⟩:=WP.V5.SourceUnbox.exists_original_probability_full_positive_formula W0 S
 refine ⟨F,hRep,?_⟩
 intro T g n hg R hR j hj hLarge f
 have h:=hMean T g n hg R hR j hj hLarge f
 have he:=literal_full_formula_eq F g n R hR j hj f h.2.1
 exact ⟨h.1.trans he.symm,h.2⟩

end WP.V5.RootFunctional
