import Papers.WP.Proof.Local.GenuineCutSupport.Invariance
import Papers.WP.Proof.Local.GenuineCutSupport.Borel
import Papers.WP.Proof.Local.NativeRootBudget.Nonzero

/-! Full-Aut invariant positive excess-complexity observable, built from
actual NN component fibres; no root selection is made. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.ExcessTypes
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.ActualSupportFunctor WP.V5.NativeRootBudget
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 {n r:ℕ}(D:MulticurveCutData n r)(st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))

def excessObservable (R:ℝ)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
 (t:CutModuli (W0:=W0) (D:=D) S st):ℝ≥0∞:=
 ∑c:Fin D.components,if rootCap R j+2<2*D.genus c+D.boundaryCount c then
  componentFibre W0 S D st R j f hf c t else 0

theorem measurable_excessObservable (R:ℝ)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f):
 Measurable (excessObservable W0 S D st R j f hf):=by
 apply Finset.measurable_sum
 intro c _hc
 by_cases h:rootCap R j+2<2*D.genus c+D.boundaryCount c
 · simpa only [ite_eq_left h] using measurable_componentFibre W0 S D st R j f hf c
 · simpa only [ite_eq_right h] using (measurable_const:
    Measurable (fun _:CutModuli (W0:=W0) (D:=D) S st=>(0:ℝ≥0∞)))

theorem excessObservable_invariant (R:ℝ)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f):
 InvariantObservable W0 S D st (excessObservable W0 S D st R j f hf):=by
 intro t u htu
 obtain ⟨_hx,a,ha⟩:=htu
 have hc:∀c,componentFibre W0 S D st R j f hf c t=
  componentFibre W0 S D st R j f hf (a.vertexEquiv c) u:=by
   intro c
   obtain ⟨rho,sigma,q,hrho,hsigma,hq,_hperipheral⟩:=ha c
   rw [componentFibre_of_representedBy W0 S D st R j f hf c t rho hrho,
    componentFibre_of_representedBy W0 S D st R j f hf (a.vertexEquiv c) u sigma hsigma]
   exact actualFibre_conjugacy R j f hf _ _ q hq
 unfold excessObservable
 exact Fintype.sum_equiv a.vertexEquiv _ _ (by
  intro c
  have he:(rootCap R j+2<2*D.genus c+D.boundaryCount c)↔
   (rootCap R j+2<2*D.genus (a.vertexEquiv c)+D.boundaryCount (a.vertexEquiv c)):=by
    rw [a.genus_eq c,←a.boundaryCount_eq c]
  by_cases h:rootCap R j+2<2*D.genus c+D.boundaryCount c
  · rw [ite_eq_left h,ite_eq_left (he.mp h)]
    exact hc c
  · have h':¬rootCap R j+2<2*D.genus (a.vertexEquiv c)+D.boundaryCount (a.vertexEquiv c):=
      fun hh=>h (he.mpr hh)
    rw [ite_eq_right h,ite_eq_right h'])

end WP.V5.ExcessTypes
