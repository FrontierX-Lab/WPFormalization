import Papers.WP.Proof.Local.SourceMeanScaling.Functional
import Papers.WP.Proof.Local.SourceRootLengthSupport.Terminal

/-! The actual generic child law yields a true zero NN product integral for
all excess-complexity components. No arbitrary full-cover area is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.PrintedPlanarNN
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
/-- The true positive-part source integral is nonnegative on every original root. -/
theorem actual_source_integral_nonneg (a k:ℕ)(st:WP.Stable 0 (a+k))
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)(L:PositiveLengths k):
 0 ≤ sourceWPIntegral F 0 a k st L.val L.property R hR j hj (positiveTest f):=by
 unfold sourceWPIntegral
 exact integral_nonneg (actual_family_positive_nonneg W0 S F hF _ _ st _ _ R hR j hj f)

include hF in
/-- Positivity uses the same actual represented source family and positive test. -/
theorem actual_planar_density_nonneg (a k:ℕ)(st:WP.Stable 0 (a+k))
 (lam:ℝ)(hlam:0<lam)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
 (L:PositiveLengths k):0≤planarRootDensity F a k st lam R hR j hj (positiveTest f) L:=by
 have hx:WP.XR (WP.densityY lam)∈Ico (0:ℝ) WP.xCritical:=by
  have h:=(WP.Analysis.physicalDensitySaddle_spec (lam/2) (by positivity)).1
  rw [show 2*(lam/2)=lam by ring] at h
  exact ⟨h.1.le,h.2⟩
 have hcap(s:Fin k):0≤(planarCapSeries P G (L.val s) (WP.XR (WP.densityY lam))).re:=by
  rw [←(WP.V5.CoefficientsVolume.PlanarCap.cap_real_hasSum P G (L.val s) _ (L.property s).le hx).tsum_eq]
  exact tsum_nonneg (fun n=>mul_nonneg
   (WP.V5.CoefficientsVolume.PlanarCap.cap_coefficient_nonneg P G (L.val s) n)
   (pow_nonneg hx.1 _))
 unfold planarRootDensity
 exact mul_nonneg
  (mul_nonneg (div_nonneg (actual_source_integral_nonneg W0 S F hF a k st R hR j hj f L) (by positivity))
   (div_nonneg (mul_nonneg (zpow_nonneg hx.1 _) (zpow_nonneg (by positivity) _)) (by positivity)))
  (Finset.sum_nonneg (fun i _=>mul_nonneg (WP.one_le_boundaryFactor _ _ |>.trans' (by norm_num))
   (Finset.prod_nonneg (fun s _=>hcap s))))

include hF in
/-- The same full-orthant real type integral is nonnegative. -/
theorem actual_full_type_nonneg (a k:ℕ)(st:WP.Stable 0 (a+k))
 (lam:ℝ)(hlam:0<lam)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 0≤fullPlanarTypeIntegral F a k st lam R hR j hj (positiveTest f):=by
 exact integral_nonneg (fun L=>mul_nonneg
  (actual_planar_density_nonneg W0 S F hF a k st lam hlam R hR j hj f L)
  (Finset.prod_nonneg (fun i _=> (L.property i).le)))

include hF in
/-- Ordinary real integral and its genuine nonnegative integral agree. -/
theorem actual_type_ofReal_eq_lintegral (a k:ℕ)(st:WP.Stable 0 (a+k))
 (lam:ℝ)(hlam:0<lam)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 ENNReal.ofReal (fullPlanarTypeIntegral F a k st lam R hR j hj (positiveTest f))=
  ∫⁻L:PositiveLengths k,ENNReal.ofReal
   (planarRootDensity F a k st lam R hR j hj (positiveTest f) L)*
    ∏i,ENNReal.ofReal (L.val i) ∂positiveLengthMeasure:=by
 have hp(L:PositiveLengths k):0≤planarRootDensity F a k st lam R hR j hj (positiveTest f) L:=
  actual_planar_density_nonneg W0 S F hF a k st lam hlam R hR j hj f L
 unfold fullPlanarTypeIntegral
 rw [ofReal_integral_eq_lintegral_ofReal
  (WP.V5.MeanScale.full_planar_type_integrable_bounded W0 S F hF a k st lam hlam R hR j hj (positiveTest f))
  (Filter.Eventually.of_forall (fun L=>mul_nonneg (hp L) (Finset.prod_nonneg (fun i _=>(L.property i).le))))]
 apply lintegral_congr
 intro L
 rw [ENNReal.ofReal_mul (hp L),ENNReal.ofReal_prod_of_nonneg (fun i _=>(L.property i).le)]

end WP.V5.PrintedPlanarNN
