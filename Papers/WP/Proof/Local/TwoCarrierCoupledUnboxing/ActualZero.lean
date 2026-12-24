import Papers.WP.Proof.Local.TwoCarrierCoupledUnboxing.Identified
import Papers.WP.Proof.Local.TwoCarrierCoupledUnboxing.Observable

/-! The actual full-support root sum is the invariant child-moduli
observable for the SAME identified family. No arbitrary Fin root is assumed
Aut-invariant, and no fibre equality is a new source input. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.ActualPairUnbox
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.ActualSupportFunctor
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicCusps
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
  {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (Slices:ClassicalBorderedSlices W0)
  {g n r:ℕ} (D:MulticurveCutData n r) (W:ℝ)
  (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c)) (hg:WP.Stable g n)
  (F:∀p:ActualPoint A hcA beta D W,PieceTuple (G:=G) D (actualLengths A hcA beta D W p).val)

include hg in
/-- The actual invariant shape sum vanishes identically outside the
original source box, for any larger actual window and ALL NN tests. -/
theorem actual_outside_shape_sum_zero
 (hF:PointwiseReindexedFamily A hcA beta D W W0 Slices st F)
 (M:ℕ)(R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)
 (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)(q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q)
 (X:G.Moduli g n (fun _=>0)) :
 trueShapeSum A hcA beta D W W0 Slices st F
   (outsideObservable W0 Slices D st (WP.V5.Stage1.DisjointSourceWindow.pairCurveWindow R S j k) M R S j k f hf q hq) X=0:=by
 unfold trueShapeSum
 apply ENNReal.tsum_eq_zero.mpr
 intro sigma
 split_ifs with hIso
 · unfold outsideObservable
   split_ifs with hBad
   · exact identified_pair_observable_zero A hcA W0 Slices D W beta st hg F
       ⟨X,sigma,hIso⟩ hF M R S hR hS j k f hf q hq hBad
   · rfl
 · rfl

end WP.V5.ActualPairUnbox
