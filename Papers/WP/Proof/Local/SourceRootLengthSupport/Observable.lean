import Papers.WP.Proof.Local.SourceRootLengthSupport.Actual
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
namespace WP.V5.RootLength
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.ActualSupportFunctor WP.V5.NativeRootBudget
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 {n r:ℕ}(D:MulticurveCutData n r)(st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))

def badLengthObservable (M:ℕ)(R:ℝ)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
 (t:CutModuli (W0:=W0) (D:=D) S st):ℝ≥0∞:=
 if ∃e,4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)<t.1.val e then carrierObservable W0 S D st M R j f hf t else 0

theorem measurable_badLengthObservable (M:ℕ)(R:ℝ)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f):
 Measurable (badLengthObservable W0 S D st M R j f hf):=by
 have hs:MeasurableSet {t:CutModuli (W0:=W0) (D:=D) S st|
   ∃e,4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)<t.1.val e}:=by
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro e
  exact measurableSet_lt measurable_const
   ((measurable_pi_apply e).comp (measurable_fst.comp (comap_measurable (cutModuliToTotal W0 S D st))))
 exact (measurable_carrierObservable W0 S D st M R j f hf).piecewise hs measurable_const

theorem badLengthObservable_invariant (M:ℕ)(R:ℝ)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f):
 InvariantObservable W0 S D st (badLengthObservable W0 S D st M R j f hf):=by
 intro t u htu
 have hx:=htu.1
 unfold badLengthObservable
 have he:(∃e,4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)<t.1.val e)↔
  (∃e,4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)<u.1.val e):=by rw [hx]
 by_cases hb:∃e,4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)<t.1.val e
 · rw [ite_eq_left hb,ite_eq_left (he.mp hb)]
   exact carrierObservable_invariant W0 S D st M R j f hf t u htu
 · rw [ite_eq_right hb,ite_eq_right (fun hu=>hb (he.mpr hu))]

end WP.V5.RootLength
