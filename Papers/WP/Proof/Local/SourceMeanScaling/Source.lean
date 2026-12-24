import Papers.WP.Proof.Local.SourceMeanScaling.Native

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
namespace WP.V5.MeanScale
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
/-- Ordinary positive rescaling of the SAME original window test. -/
def scaleTest {R:ℝ}{j:ℕ}(c:ℝ)(hc:0≤c)(f:BorelWindowTest R j):BorelWindowTest R j:=
 ⟨fun a=>c*f.val a,measurable_const.mul f.property.1,by
  obtain ⟨C,hC,hf⟩:=f.property.2
  refine ⟨c*C,mul_nonneg hc hC,?_⟩
  intro a
  rw [abs_mul,abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (hf a) hc⟩

theorem extend_scaleTest {R:ℝ}{j:ℕ}(c:ℝ)(hc:0≤c)(f:BorelWindowTest R j):
 extendWindowTest (scaleTest c hc f).val=fun a=>c*extendWindowTest f.val a:=by
 funext a
 unfold extendWindowTest scaleTest
 split_ifs <;> simp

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
/-- The actual source family is genuinely homogeneous, by its complete
raw representative identity, rather than an extra scalar-law hypothesis. -/
theorem actual_family_scale (c:ℝ)(hc:0≤c)(g n:ℕ)(st:WP.Stable g n)
 (L:Fin n→ℝ)(hL:∀i,0≤L i)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)
 (f:BorelWindowTest R j)(Y:G.Moduli g n L):
 F g n st L hL R hR j hj (scaleTest c hc f) Y=c*F g n st L hL R hR j hj f Y:=by
 let q:=((S.typeSource g n st).toOriginal L hL).symm Y
 obtain ⟨rho,hrho⟩:∃rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L,
  toModuli rho=q:=Quot.exists_rep q
 have hy:((S.typeSource g n st).toOriginal L hL) (toModuli rho)=Y:=by
  rw [hrho]
  exact ((S.typeSource g n st).toOriginal L hL).apply_symm_apply Y
 rw [←hy,hF,hF,extend_scaleTest]
 exact signedFibre_nonneg_mul _ R j c hc _

include hF in
theorem sourceWPIntegral_scale (c:ℝ)(hc:0≤c)(h a k:ℕ)(st:WP.Stable h (a+k))
 (x:Fin k→ℝ)(hx:∀i,0<x i)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 sourceWPIntegral F h a k st x hx R hR j hj (scaleTest c hc f)=
  c*sourceWPIntegral F h a k st x hx R hR j hj f:=by
 unfold sourceWPIntegral
 simp_rw [actual_family_scale W0 S F hF]
 exact integral_const_mul c _

open WP.V5.Stage1.AnnularBound WP.V5.Stage1.CyclicModels WP.V5.Local.CarrierIntegrability
open WP.V5.AnnularMean

theorem parabolicWindowFibre_scale {R:ℝ}{j:ℕ}(c:ℝ)(hc:0≤c)(f:BorelWindowTest R j):
 parabolicWindowFibre R j (scaleTest c hc f).val=c*parabolicWindowFibre R j f.val:=by
 unfold parabolicWindowFibre parabolicSignedFibre
 rw [extend_scaleTest]
 simp_rw [signedQuotientTupleSum_mul]
 exact integral_const_mul c _

theorem hyperbolicWindowFibre_scale {R:ℝ}{j:ℕ}(c:ℝ)(hc:0≤c)(f:BorelWindowTest R j)
 (L:ℝ)(hL:0<L):
 hyperbolicWindowFibre L hL R j (scaleTest c hc f).val=c*hyperbolicWindowFibre L hL R j f.val:=by
 unfold hyperbolicWindowFibre hyperbolicSignedFibre
 rw [extend_scaleTest]
 simp_rw [signedQuotientTupleSum_mul]
 exact integral_const_mul c _

theorem annularWeight_scale {R:ℝ}{j:ℕ}(c:ℝ)(hc:0≤c)(f:BorelWindowTest R j)(L:ℝ):
 annularWeight R j (scaleTest c hc f).val L=c*annularWeight R j f.val L:=by
 by_cases hL:0<L
 · rw [annularWeight_pos _ _ _ _ hL,annularWeight_pos _ _ _ _ hL]
   exact hyperbolicWindowFibre_scale c hc f L hL
 · rw [annularWeight_nonpos _ _ _ _ (le_of_not_gt hL),annularWeight_nonpos _ _ _ _ (le_of_not_gt hL),mul_zero]

theorem prelimitWindowIntegral_scale (SB:SourceBundle A hcA)(g n:ℕ)(st:WP.Stable g n)
 (R:ℝ)(j:ℕ)(c:ℝ)(hc:0≤c)(f:BorelWindowTest R j):
 prelimitWindowIntegral SB g n st R j (scaleTest c hc f).val=c*prelimitWindowIntegral SB g n st R j f.val:=by
 unfold prelimitWindowIntegral
 rw [extend_scaleTest]
 exact integral_const_mul c _

end WP.V5.MeanScale
