import Papers.WP.Proof.Local.PrintedPlanarNN.Positive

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
/-- Exact real-to-NN conversion of the complete printed a/k sum.
The only model hypothesis identifies the original family on represented surfaces. -/
theorem actual_printed_nn_sum_eq (lam:ℝ)(hlam:0<lam)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 (∑'k:ℕ,∑'a:ℕ,if st:WP.Stable 0 (a+k) then
  ENNReal.ofReal ((k.factorial:ℝ)⁻¹)*
   (∫⁻L:PositiveLengths k,ENNReal.ofReal
    (planarRootDensity F a k st lam R hR j hj (positiveTest f) L)*
    ∏i,ENNReal.ofReal (L.val i) ∂positiveLengthMeasure) else 0)=
 ENNReal.ofReal (fullPrintedPlanarFormula F lam R hR j hj (positiveTest f)):=by
 let t:ℕ→ℕ→ℝ:=fun k a=>if st:WP.Stable 0 (a+k) then
  fullPlanarTypeIntegral F a k st lam R hR j hj (positiveTest f) else 0
 have hn(k a:ℕ):0≤t k a:=by
  dsimp only [t]
  split_ifs with st
  · exact actual_full_type_nonneg W0 S F hF a k st lam hlam R hR j hj f
  · exact le_rfl
 have ha:=full_printed_planar_absolute_summable W0 S F hF lam R hR j hj (positiveTest f)
 have hi(k:ℕ):Summable (t k):=by
  have h:=ha.2 k
  simpa only [t,abs_of_nonneg (hn k _)] using h
 have ho:Summable (fun k:ℕ=>(k.factorial:ℝ)⁻¹*∑'a:ℕ,t k a):=by
  have h:=ha.1
  simpa only [t,abs_of_nonneg (hn _ _)] using h
 have he(k a:ℕ):
  (if st:WP.Stable 0 (a+k) then
   ENNReal.ofReal ((k.factorial:ℝ)⁻¹)*
    (∫⁻L:PositiveLengths k,ENNReal.ofReal
      (planarRootDensity F a k st lam R hR j hj (positiveTest f) L)*
      ∏i,ENNReal.ofReal (L.val i) ∂positiveLengthMeasure) else 0)=
   ENNReal.ofReal ((k.factorial:ℝ)⁻¹*t k a):=by
  dsimp only [t]
  split_ifs with st
  · rw [←actual_type_ofReal_eq_lintegral W0 S F hF a k st lam hlam R hR j hj f,
      ENNReal.ofReal_mul (by positivity)]
  · simp
 calc
  _=∑'k:ℕ,∑'a:ℕ,ENNReal.ofReal ((k.factorial:ℝ)⁻¹*t k a):=by
   apply tsum_congr;intro k
   apply tsum_congr;intro a
   exact he k a
  _=∑'k:ℕ,ENNReal.ofReal ((k.factorial:ℝ)⁻¹*∑'a:ℕ,t k a):=by
   apply tsum_congr;intro k
   rw [←ENNReal.ofReal_tsum_of_nonneg (fun a=>mul_nonneg (by positivity) (hn k a))
    ((hi k).mul_left _),tsum_mul_left]
  _=ENNReal.ofReal (∑'k:ℕ,(k.factorial:ℝ)⁻¹*∑'a:ℕ,t k a):=
   (ENNReal.ofReal_tsum_of_nonneg (fun k=>mul_nonneg (by positivity) (tsum_nonneg (hn k))) ho).symm
  _=_:=rfl

include hF in
/-- The actual complete NN sum is finite, as a proved consequence of the same real formula. -/
theorem actual_printed_nn_sum_ne_top (lam:ℝ)(hlam:0<lam)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 (∑'k:ℕ,∑'a:ℕ,if st:WP.Stable 0 (a+k) then
  ENNReal.ofReal ((k.factorial:ℝ)⁻¹)*
   (∫⁻L:PositiveLengths k,ENNReal.ofReal
    (planarRootDensity F a k st lam R hR j hj (positiveTest f) L)*
    ∏i,ENNReal.ofReal (L.val i) ∂positiveLengthMeasure) else 0)≠∞:=by
 rw [actual_printed_nn_sum_eq W0 S F hF lam hlam R hR j hj f]
 exact ENNReal.ofReal_ne_top

end WP.V5.PrintedPlanarNN
