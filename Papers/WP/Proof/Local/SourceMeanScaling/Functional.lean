import Papers.WP.Proof.Local.SourceMeanScaling.Source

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

open WP.V5.RootLength WP.V5.ExcessTypes WP.V5.PlanarLimit WP.V5.GenuineChildCut
open WP.V5.OuterAssembly WP.V5.AnnularMean WP.V5.Stage1.AnnularBound

include hF in
theorem planarRootDensity_scale (c:ℝ)(hc:0≤c)(a k:ℕ)(st:WP.Stable 0 (a+k))
 (lam R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)(x:PositiveLengths k):
 planarRootDensity F a k st lam R hR j hj (scaleTest c hc f) x=
  c*planarRootDensity F a k st lam R hR j hj f x:=by
 unfold planarRootDensity
 rw [sourceWPIntegral_scale W0 S F hF]
 ring

include hF in
theorem fullPlanarTypeIntegral_scale (c:ℝ)(hc:0≤c)(a k:ℕ)(st:WP.Stable 0 (a+k))
 (lam R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 fullPlanarTypeIntegral F a k st lam R hR j hj (scaleTest c hc f)=
  c*fullPlanarTypeIntegral F a k st lam R hR j hj f:=by
 unfold fullPlanarTypeIntegral
 simp_rw [planarRootDensity_scale W0 S F hF]
 have he:(fun x:PositiveLengths k=>c*planarRootDensity F a k st lam R hR j hj f x*∏i,x.val i)=
  fun x=>c*(planarRootDensity F a k st lam R hR j hj f x*∏i,x.val i):=by funext x;ring
 rw [he,integral_const_mul]

include hF in
theorem fullPrintedPlanarFormula_scale (c:ℝ)(hc:0≤c)(lam R:ℝ)(hR:0≤R)
 (j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 fullPrintedPlanarFormula F lam R hR j hj (scaleTest c hc f)=
  c*fullPrintedPlanarFormula F lam R hR j hj f:=by
 unfold fullPrintedPlanarFormula
 simp_rw [fullPlanarTypeIntegral_scale W0 S F hF]
 have ha(k:ℕ):
  (∑'a:ℕ,if st:WP.Stable 0 (a+k) then c*fullPlanarTypeIntegral F a k st lam R hR j hj f else 0)=
   c*∑'a:ℕ,if st:WP.Stable 0 (a+k) then fullPlanarTypeIntegral F a k st lam R hR j hj f else 0:=by
    rw [←tsum_mul_left]
    apply tsum_congr
    intro a
    split_ifs <;> simp
 simp_rw [ha]
 calc
  _=∑'k:ℕ,c*((k.factorial:ℝ)⁻¹*∑'a:ℕ,if st:WP.Stable 0 (a+k) then
    fullPlanarTypeIntegral F a k st lam R hR j hj f else 0):=by
      apply tsum_congr;intro k;ring
  _=_:=tsum_mul_left

include hF in
/-- All three original source components, not an arbitrary chosen scalar
limit, have the genuine positive scalar law on every bounded Borel test. -/
theorem fullPrintedLimitFunctional_scale (c:ℝ)(hc:0≤c)(lam R:ℝ)(hR:0≤R)
 (j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 fullPrintedLimitFunctional F lam R hR j hj (scaleTest c hc f)=
  c*fullPrintedLimitFunctional F lam R hR j hj f:=by
 unfold fullPrintedLimitFunctional
 rw [parabolicWindowFibre_scale,fullPrintedPlanarFormula_scale W0 S F hF]
 have he:(fun t:ℝ=>annularWeight R j (scaleTest c hc f).val t*t*WP.boundaryFactor (WP.densityY lam) t*
  (WP.Task2.CoefficientsWindows.planarCapSeries P G t (WP.XR (WP.densityY lam))).re)=
  fun t=>c*(annularWeight R j f.val t*t*WP.boundaryFactor (WP.densityY lam) t*
   (WP.Task2.CoefficientsWindows.planarCapSeries P G t (WP.XR (WP.densityY lam))).re):=by
    funext t
    rw [annularWeight_scale]
    ring
 rw [he,integral_const_mul]
 ring

/-- A true ordinary normalization of bounded tests, with a strictly positive
scale even when the original bound is zero. -/
theorem exists_unit_rescaling {R:ℝ}{j:ℕ}(f:BorelWindowTest R j)(C:ℝ)(hC:0≤C)
 (hf:∀t,|f.val t|≤C):
 ∃q:BorelWindowTest R j,(∀t,|q.val t|≤1) ∧ f=scaleTest (C+1) (by positivity) q:=by
 have hr:0<C+1:=by positivity
 let q:=scaleTest (C+1)⁻¹ (inv_nonneg.mpr hr.le) f
 refine ⟨q,?_,?_⟩
 · intro t
   change |(C+1)⁻¹*f.val t|≤1
   rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hr.le)]
   calc
    _≤(C+1)⁻¹*C:=mul_le_mul_of_nonneg_left (hf t) (inv_nonneg.mpr hr.le)
    _≤(C+1)⁻¹*(C+1):=mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hr.le)
    _=1:=inv_mul_cancel₀ hr.ne'
 · apply Subtype.ext
   funext t
   change f.val t=(C+1)*((C+1)⁻¹*f.val t)
   rw [←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

include hF in
/-- Full positive-orthant absolute integrability now holds for EVERY
bounded Borel original test, rather than only the unit ball. -/
theorem full_planar_type_integrable_bounded (a k:ℕ)(st:WP.Stable 0 (a+k))
 (lam:ℝ)(hlam:0<lam)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 Integrable (fun x:PositiveLengths k=>planarRootDensity F a k st lam R hR j hj f x*∏i,x.val i)
  positiveLengthMeasure:=by
 obtain ⟨C,hC,hf⟩:=f.property.2
 obtain ⟨q,hq,he⟩:=exists_unit_rescaling f C hC hf
 have hi:=full_planar_type_integrable W0 S F hF a k st lam hlam R hR j hj q hq
 rw [he]
 simp_rw [planarRootDensity_scale W0 S F hF]
 have hfun:(fun x:PositiveLengths k=>(C+1)*planarRootDensity F a k st lam R hR j hj q x*∏i,x.val i)=
  fun x=>(C+1)*(planarRootDensity F a k st lam R hR j hj q x*∏i,x.val i):=by funext x;ring
 rw [hfun]
 exact hi.const_mul (C+1)

end WP.V5.MeanScale
