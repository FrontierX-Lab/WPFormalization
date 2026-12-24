import Papers.WP.Proof.Local.SourceSignedCutIntegral.AllTypes
import Papers.WP.Proof.Local.SourceWPOuterAssembly.Labels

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
namespace WP.V5.OuterAssembly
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

/-- Actual original one-carrier WP expectation with every source slot,
genus and cusp allocation and its exact factorial/Jacobian coefficient.
The physical box is still explicit; no unproved cutoff is deleted. ONE F
precedes all types/tests, and every literal source term is integrable. -/
theorem exists_original_probability_boxed_exterior_formula :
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
       boxedExteriorFormula (n:=n) F g R hR j hj f/(cuspVolume G g n)) ∧
     ∀(k:ℕ)(p:SlotPattern k)(h0 a:ℕ)(hr:WP.Stable h0 (a+k)),
       2*h0+a+k≤rootCap R j+2→∀E:ExteriorAllocation p g n h0 a,
         Integrable (fun y=>WP.V5.SourceLabels.exteriorPhysicalKernel p F g h0 a hr E y R hR j hj f)
           (orderedLengthMeasure (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))) := by
 obtain ⟨F,hRep,hMean,hTerms⟩:=exists_actual_joint_source_family W0 S
 refine ⟨F,hRep,?_⟩
 intro T g n hg R hR j hj hLarge f
 have h:=hMean T g n hg R hR j hj hLarge f
 have he:=original_cases_eq_ordered_source W0 S F hRep T g R hR j hj f h.1
 have hf:=ordered_source_eq_canonical W0 S F hRep T g hg R hR j hj hLarge f
 have hx:=canonical_source_eq_exterior W0 S F hRep T g hg R hR j hj hLarge f
 refine ⟨h.2.trans (congrArg (fun v:ℝ=>v/cuspVolume G g n) (he.trans (hf.trans hx))),?_⟩
 intro k p h0 a hr hBudget E
 exact hTerms T g n hg R hR j hj hLarge f k p h0 a hr hBudget E

/-- Actual original signed WP frame expectation when the cusp count is large.
In particular it gives the complete boxed exterior-allocation identity for
finite WP spheres, with the literal symmetry factors and physical Jacobian. -/
theorem original_probability_boxed_exterior_formula_large_cusps
    (F : FibreFamily G)
    (hF : ∀ (a b : ℕ) (st : WP.Stable a b) (L : Fin b → ℝ) (hL : ∀ i, 0 ≤ L i)
      (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
      (rho : MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
      F a b st L hL R hR j hj f ((S.typeSource a b st).toOriginal L hL (toModuli rho)) =
        WP.V5.ActualSignedFibre.signedFibre
          (WP.V5.ActualCutFibres.representedCoreGroup (W0.typeData a b st).referencePeripheral L rho)
          R j (extendWindowTest f.val))
    (T : MulticurveTopology.{u,v,w,z} G H) (g n : ℕ) (hg : WP.Stable g n)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (hLarge : rootCap R j + 2 < n)
    (f : BorelWindowTest R j) :
    (∫ X, WP.V5.OuterSigned.sourceSigned (A.model g n X) (hc g n X)
      (SB.regularity g n hg X) R j (extendWindowTest f.val) ∂wpProbability G g n) =
      boxedExteriorFormula (n := n) F g R hR j hj f / cuspVolume G g n := by
  have h11 : (g,n) ≠ (1,1) := by
    intro h
    have hn := congrArg Prod.snd h
    dsimp at hn
    omega
  have h20 : (g,n) ≠ (2,0) := by
    intro h
    have hn := congrArg Prod.snd h
    dsimp at hn
    omega
  obtain ⟨hCases,hMean⟩ := original_signed_wp_type_cases_large_cusps W0 S F hF T g n R j
    hg h11 h20 hR hLarge hj f
  have hOrdered := original_cases_eq_ordered_source W0 S F hF T g R hR j hj f hCases
  have hCanonical := ordered_source_eq_canonical_all_signatures W0 S F hF g R hR j hj f (n := n)
  have hLabels := canonical_source_eq_exterior_all_signatures W0 S F hF g R hR j hj f (n := n)
  rw [hMean,hOrdered,hCanonical,hLabels]

end WP.V5.OuterAssembly
