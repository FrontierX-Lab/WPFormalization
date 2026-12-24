import Papers.WP.Proof.Local.GenuineCutSupport.Integration

/-! The actual all-root NN observable restricted to the complement of the
source physical box. This remains invariant under the FULL ambiguity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped ENNReal BigOperators Classical
namespace WP.V5.ActualStarCutoff
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.CutSupport
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}
 {hc:CompleteAmbient A}{SB:SourceBundle A hc}
 (W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 {n r:ℕ}(D:MulticurveCutData n r)(st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))

def outsideObservable (L:ℝ)(M:ℕ)(R:ℝ)(j:ℕ)
 (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
 (t:CutModuli (W0:=W0) (D:=D) S st):ℝ≥0∞ :=
 if ∃e:Fin r,L<t.1.val e then carrierObservable W0 S D st M R j f hf t else 0

theorem measurable_bad_lengths (L:ℝ) :
 MeasurableSet {t:CutModuli (W0:=W0) (D:=D) S st|∃e:Fin r,L<t.1.val e}:=by
 have hs:MeasurableSet (⋃e:Fin r,{t:CutModuli (W0:=W0) (D:=D) S st|L<t.1.val e}):=by
   apply MeasurableSet.iUnion
   intro e
   exact measurableSet_lt measurable_const ((measurable_pi_apply e).comp
     (measurable_fst.comp (comap_measurable (cutModuliToTotal W0 S D st))))
 convert hs using 1
 ext t
 simp only [Set.mem_ofPred_eq,Set.mem_iUnion]

theorem measurable_outsideObservable (L:ℝ)(M:ℕ)(R:ℝ)(j:ℕ)
 (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f):
 Measurable (outsideObservable W0 S D st L M R j f hf):=by
 exact Measurable.ite (measurable_bad_lengths W0 S D st L)
   (measurable_carrierObservable W0 S D st M R j f hf) measurable_const

theorem outsideObservable_invariant (L:ℝ)(M:ℕ)(R:ℝ)(j:ℕ)
 (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f):
 InvariantObservable W0 S D st (outsideObservable W0 S D st L M R j f hf):=by
 intro t u htu
 have hx:(∃e:Fin r,L<t.1.val e)↔(∃e:Fin r,L<u.1.val e):=by rw [htu.1]
 unfold outsideObservable
 by_cases hb:∃e:Fin r,L<t.1.val e
 · simp only [ite_eq_left hb,ite_eq_left (hx.mp hb)]
   exact carrierObservable_invariant W0 S D st M R j f hf t u htu
 · simp only [ite_eq_right hb,ite_eq_right (fun h=>hb (hx.mpr h))]

end WP.V5.ActualStarCutoff
