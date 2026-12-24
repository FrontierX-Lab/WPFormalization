import Papers.WP.Proof.Local.SourceRootLengthSupport.Source
import Papers.WP.Proof.Local.SourceExcessTypeVanishing.Integral

/-! The actual generic child law yields a true zero NN product integral for
all excess-complexity components. No arbitrary full-cover area is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.RootLength
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.ActualSupportFunctor WP.V5.NativeRootBudget
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutComponentFamily WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.RawFibre WP.V5.SignedCutIntegral WP.V5.ActualCutFibres WP.V5.ActualSignedFibre
open WP.V5.Local.TupleIntegral WP.V5.Local.CutSlot WP.V5.BoundaryRelabelProposal.Actual
open WP.V5.CoefficientsVolume WP.V5.CoefficientsVolume.Continuation WP.Task2.CoefficientsWindows
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{0,v} P}
 {H:HyperbolicCurveGeometry.{0,v,w} G}{A:AmbientRealization H}{hcA:CompleteAmbient A}
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
  (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
  (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
  F g n st L hL R hR j hj f
   ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
    signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
      R j (extendWindowTest f.val))

open WP.V5.ExcessTypes WP.V5.PlanarLimit WP.V5.RootRegularity WP.V5.OuterAssembly WP.V5.CutEdgeReindex

def fullPlanarTypeIntegral (F:FibreFamily G)(a k:ℕ)(st:WP.Stable 0 (a+k))
 (lam R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):ℝ:=
 ∫x:PositiveLengths k,planarRootDensity F a k st lam R hR j hj f x*∏i,x.val i
  ∂positiveLengthMeasure

include hF in
/-- The printed density on the WHOLE positive orthant is a.e. equal to its
actual bounded-box restriction. The SAME signed I_f supplies the support. -/
theorem planar_integrand_ae_indicator (a k:ℕ)(st:WP.Stable 0 (a+k))
 (lam R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 (fun x:PositiveLengths k=>planarRootDensity F a k st lam R hR j hj f x*∏i,x.val i)
  =ᵐ[positiveLengthMeasure]
  (physicalBox k (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))).indicator
   (fun x:PositiveLengths k=>planarRootDensity F a k st lam R hR j hj f x*∏i,x.val i):=by
 by_cases hk:0<k
 · have hs:=source_planar_length_support_ae W0 S F hF a k st hk R hR j hj f
   filter_upwards [hs] with x hx
   by_cases hb:x∈physicalBox k (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))
   · simp only [Set.indicator_of_mem hb]
   · have hbad:∃e,4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)<x.val e:=by
      simpa only [physicalBox,Set.mem_ofPred_eq,not_forall,not_le] using hb
     have hI:=hx hbad
     rw [Set.indicator_of_notMem hb]
     simp only [planarRootDensity,hI,zero_div,zero_mul]
 · have hk:k=0:=by omega
   subst k
   exact Filter.Eventually.of_forall (fun x=>by
    by_cases hb:x∈physicalBox 0 (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))
    · simp only [Set.indicator_of_mem hb]
    · rw [Set.indicator_of_notMem hb]
      simp only [planar_density_zero_order,zero_mul])

include hF in
/-- Genuine full-orthant signed integrability and the exact unboxing
identity, with no physical cutoff premise added to the source family. -/
theorem full_planar_type_integrable (a k:ℕ)(st:WP.Stable 0 (a+k))
 (lam:ℝ)(hlam:0<lam)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
 (f:BorelWindowTest R j)(hf:∀t,|f.val t|≤1):
 Integrable (fun x:PositiveLengths k=>planarRootDensity F a k st lam R hR j hj f x*∏i,x.val i)
  positiveLengthMeasure:=by
 have hs:MeasurableSet (physicalBox k (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))):=by
  unfold physicalBox
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro e
  exact measurableSet_le ((measurable_pi_apply e).comp measurable_subtype_coe) measurable_const
 have hi:=actual_planar_type_integrable_all W0 S F hF a k st lam hlam R hR j hj f hf
 have hi':Integrable ((physicalBox k (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))).indicator
   (fun x:PositiveLengths k=>planarRootDensity F a k st lam R hR j hj f x*∏i,x.val i))
    positiveLengthMeasure:=(integrable_indicator_iff hs).mpr hi
 exact hi'.congr (planar_integrand_ae_indicator W0 S F hF a k st lam R hR j hj f).symm

include hF in
theorem full_planar_type_eq_boxed (a k:ℕ)(st:WP.Stable 0 (a+k))
 (lam R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 fullPlanarTypeIntegral F a k st lam R hR j hj f=planarTypeIntegral F a k st lam R hR j hj f:=by
 have hs:MeasurableSet (physicalBox k (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))):=by
  unfold physicalBox
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro e
  exact measurableSet_le ((measurable_pi_apply e).comp measurable_subtype_coe) measurable_const
 unfold fullPlanarTypeIntegral planarTypeIntegral orderedLengthMeasure
 rw [integral_congr_ae (planar_integrand_ae_indicator W0 S F hF a k st lam R hR j hj f),integral_indicator hs]

/-- The full original a/k sum now integrates over the WHOLE positive
orthant, with the same I-hat and independent physical-slot Jacobian. -/
def fullPrintedPlanarFormula (F:FibreFamily G)(lam R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
 (f:BorelWindowTest R j):ℝ:=
 ∑'k:ℕ,(k.factorial:ℝ)⁻¹*∑'a:ℕ,if st:WP.Stable 0 (a+k) then
  fullPlanarTypeIntegral F a k st lam R hR j hj f else 0

include hF in
theorem full_printed_planar_eq_boxed (lam R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 fullPrintedPlanarFormula F lam R hR j hj f=printedPlanarFormula F lam R hR j hj f:=by
 unfold fullPrintedPlanarFormula printedPlanarFormula
 apply tsum_congr
 intro k
 congr 1
 apply tsum_congr
 intro a
 split_ifs with st
 · exact full_planar_type_eq_boxed W0 S F hF a k st lam R hR j hj f
 · rfl

end WP.V5.RootLength
