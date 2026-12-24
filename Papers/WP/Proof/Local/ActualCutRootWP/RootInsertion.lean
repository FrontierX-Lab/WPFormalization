import Papers.WP.Proof.Local.RootedWindowBijection.Summation
import Papers.WP.Proof.Local.GenuineCutSupport.Native

/-! The true root-complexity cutoff is inserted into EVERY original
actual ordered-cut root sum by proving excluded fibre values zero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.CutRootWP
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.RootedWindows WP.V5.CutSupport WP.V5.ActualSupportFunctor WP.V5.NativeRootBudget
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface)) {n r:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
  {W:ℝ} (s:Window B r W) (R:ℝ) (hR:0≤R) (j:ℕ)
  (f:(Fin j→PSL2)→ℝ≥0∞) (hf:Measurable f)

include hR hf in
/-- No complexity predicate is added as a source assumption: every
nonzero SAME actual component supplies it through its own frame window. -/
theorem actual_root_sum_eq_legitimate :
    (∑'c:{c:Fin (descriptor B hc l beta s).components//
        ∀e:Fin r,∃b:Fin 2,(descriptor B hc l beta s).edgeVertex (e,b)=c},
      orderedRootNN B hc h l beta R j f ⟨s,c⟩)=
    ∑c:Fin (descriptor B hc l beta s).components,
      if legitimateRoot (descriptor B hc l beta s) (rootCap R j) c then
        actualFibre R j f (actualComponentCoreGroup B hc h l
          (nativeTuple B hc l s) (nativeTuple_injective B hc l s)
          (nativeTuple_simple B hc l s) (nativeTuple_disjoint B hc l s) beta c) else 0 := by
  let V:=fun c:Fin (descriptor B hc l beta s).components=>
    actualFibre R j f (actualComponentCoreGroup B hc h l
      (nativeTuple B hc l s) (nativeTuple_injective B hc l s)
      (nativeTuple_simple B hc l s) (nativeTuple_disjoint B hc l s) beta c)
  have hsum:
      (∑'c:{c:Fin (descriptor B hc l beta s).components//
          ∀e:Fin r,∃b:Fin 2,(descriptor B hc l beta s).edgeVertex (e,b)=c},V c.val)=
      ∑'c:Fin (descriptor B hc l beta s).components,
        if (∀e:Fin r,∃b:Fin 2,(descriptor B hc l beta s).edgeVertex (e,b)=c) then V c else 0:=by
    change (∑'c:({c:Fin (descriptor B hc l beta s).components|
      ∀e:Fin r,∃b:Fin 2,(descriptor B hc l beta s).edgeVertex (e,b)=c}:Set _),V c.val)=_
    simpa only [Set.indicator_apply,Set.mem_ofPred_eq] using
      (tsum_subtype {c:Fin (descriptor B hc l beta s).components|
        ∀e:Fin r,∃b:Fin 2,(descriptor B hc l beta s).edgeVertex (e,b)=c} V)
  change (∑'c:{c:Fin (descriptor B hc l beta s).components//
    ∀e:Fin r,∃b:Fin 2,(descriptor B hc l beta s).edgeVertex (e,b)=c},V c.val)=_
  rw [hsum,tsum_fintype]
  apply Finset.sum_congr rfl
  intro c _hc
  by_cases hl:legitimateRoot (descriptor B hc l beta s) (rootCap R j) c
  · rw [ite_eq_left hl.1,ite_eq_left hl]
  · rw [ite_eq_right hl]
    by_cases hs:∀e:Fin r,∃b:Fin 2,(descriptor B hc l beta s).edgeVertex (e,b)=c
    · rw [ite_eq_left hs]
      by_contra hn
      exact hl ⟨hs,nonzero_component_type_bound B hc h l
        (nativeTuple B hc l s) (nativeTuple_injective B hc l s)
        (nativeTuple_simple B hc l s) (nativeTuple_disjoint B hc l s) beta c R hR j f hf hn⟩
    · exact ite_eq_right hs

end WP.V5.CutRootWP
