import Papers.WP.Proof.Local.SourceRootLengthSupport.Unbox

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

include hF in
/-- Full positive-orthant printed series is absolutely summable, by the
proved unboxing identities and the genuine finite type support. -/
theorem full_printed_planar_absolute_summable (lam R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 Summable (fun k:ℕ=>(k.factorial:ℝ)⁻¹*∑'a:ℕ,
  |if st:WP.Stable 0 (a+k) then fullPlanarTypeIntegral F a k st lam R hR j hj f else 0|) ∧
 ∀k:ℕ,Summable (fun a:ℕ=>
  |if st:WP.Stable 0 (a+k) then fullPlanarTypeIntegral F a k st lam R hR j hj f else 0|):=by
 simpa only [full_planar_type_eq_boxed W0 S F hF] using
  printed_planar_absolute_summable W0 S F hF lam R hR j hj f

/-- Original printed positive-order factorial functional: all stable planar
root types, WHOLE positive physical-length orthants, and the SAME signed I_f. -/
def fullPrintedLimitFunctional (F:FibreFamily G)(lam R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
 (f:BorelWindowTest R j):ℝ:=
 (lam/(2*Real.pi*(2+lam)))*WP.V5.Stage1.AnnularBound.parabolicWindowFibre R j f.val+
 (lam/(2*Real.pi*(2+lam)*(2*Real.pi^2)*WP.XR (WP.densityY lam)))*
  (∫t in Icc 0 R,WP.V5.AnnularMean.annularWeight R j f.val t*t*WP.boundaryFactor (WP.densityY lam) t*
   (WP.Task2.CoefficientsWindows.planarCapSeries P G t (WP.XR (WP.densityY lam))).re)+
 (lam/(2*Real.pi*(2+lam)))*fullPrintedPlanarFormula F lam R hR j hj f

include hF in
theorem total_functional_eq_full_printed (lam:ℝ)(hlam:0<lam)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 WP.V5.FiniteMean.totalLimitFunctional F lam R hR j hj f=fullPrintedLimitFunctional F lam R hR j hj f:=by
 rw [total_functional_eq_printed W0 S F hF lam hlam R hR j hj f]
 unfold printedLimitFunctional fullPrintedLimitFunctional
 rw [full_printed_planar_eq_boxed W0 S F hF]

variable (SB:SourceBundle A hcA)
include W0 S in
/-- ONE actual source family before ALL tests, sequences and finite positive
densities; the original area-normalized WP expectation converges uniformly
over ALL original unit-bounded Borel window tests to the FULL printed formula on actual positive orthants. -/
theorem exists_actual_full_printed_mean_model:
 ∃F:FibreFamily G,
 (∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:WP.V5.Local.BorderedWP.MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
   F a b st L hL R hR j hj f
     ((S.typeSource a b st).toOriginal L hL (WP.V5.Local.BorderedWP.toModuli rho))=
     WP.V5.ActualSignedFibre.signedFibre
       (WP.V5.ActualCutFibres.representedCoreGroup
         (W0.typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val)) ∧
 ∀(T:MulticurveTopology.{0,v,w,z} G H)(_MI:MirzakhaniIntegration G H T)
 (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m)),Filter.Tendsto gs Filter.atTop Filter.atTop→
 ∀lam:ℝ,0<lam→Filter.Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) Filter.atTop (nhds lam)→
 ∀(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j),∀eps:ℝ,0<eps→∃N:ℕ,∀m≥N,
 ∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
 |WP.V5.Local.TupleIntegral.prelimitWindowIntegral SB (gs m) (ns m) (hs m) R j f.val-
   fullPrintedLimitFunctional F lam R hR j hj f|≤eps:=by
 obtain ⟨F,hRep,hMean⟩:=WP.V5.FiniteMean.exists_actual_source_mean_finite_density_model SB W0 S
 refine ⟨F,hRep,?_⟩
 intro T MI gs ns hs hg lam hlam hd R hR j hj eps heps
 obtain ⟨N,hN⟩:=hMean T MI gs ns hs hg lam hlam hd R hR j hj eps heps
 refine ⟨N,?_⟩
 intro m hm f hf
 rw [←total_functional_eq_full_printed W0 S F hRep lam hlam R hR j hj f]
 exact hN m hm f hf


end WP.V5.RootLength
