import Papers.WP.Proof.Local.SourcePositiveOrthant.Formula

/-! The actual signed WP root kernel through ALL classes and EVERY original
complete Euler genus/cusp allocation. No numeric-volume model replaces I_f. -/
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
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex WP.V5.SlotMatching
open WP.V5.SourceSlotRealization WP.Critical WP.V5.Stage1.RootedClasses WP.V5.SourceLabels WP.V5.GlobalAllocation
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
open WP.V5.GenuineChildCut WP.V5.SignedCutIntegral WP.V5.NativeRootBudget WP.V5.RootType
open WP.V5.ExteriorSource WP.V5.RootCuspClass

/-- The original signed one-carrier WP expectation with ALL source slot,
genus and cusp allocations integrated over the WHOLE positive orthant.
ONE actual F precedes all types/tests, and every term is truly absolutely
integrable. Computed cut/Fricke/label choices stay inside the proof. -/
theorem exists_original_probability_positive_exterior_formula :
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
       positiveExteriorFormula (n:=n) F g R hR j hj f/(cuspVolume G g n)) ∧
     ∀(k:ℕ)(p:SlotPattern k)(h0 a:ℕ)(hr:WP.Stable h0 (a+k)),
       2*h0+a+k≤rootCap R j+2→∀E:ExteriorAllocation p g n h0 a,
         Integrable (fun y=>WP.V5.SourceLabels.exteriorPhysicalKernel p F g h0 a hr E y R hR j hj f)
           positiveLengthMeasure := by
 obtain ⟨F,hRep,hMean⟩:=WP.V5.OuterAssembly.exists_original_probability_boxed_exterior_formula W0 S
 refine ⟨F,hRep,?_⟩
 intro T g n hg R hR j hj hLarge f
 have h:=hMean T g n hg R hR j hj hLarge f
 have he:=positive_exterior_formula_eq_boxed W0 S F hRep T g hg R hR j hj hLarge f
 refine ⟨h.1.trans (congrArg (fun q:ℝ=>q/cuspVolume G g n) he.symm),?_⟩
 intro k p h0 a hr hBudget E
 exact (actual_exterior_integral_unboxed p W0 S F hRep T g h0 a hr
   hg R hR j hj hLarge f hBudget E).1

end WP.V5.SourceUnbox
