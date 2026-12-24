import Papers.WP.Proof.Local.ActualRootedSlotExpansion.Eligible
import Papers.WP.Proof.Local.GenuineCutSupport.Invariance
import Papers.WP.Proof.Local.GenuineCutSupport.Borel

/-! The actual full-child fibre consumes all its physical labellings and
source patterns. This is an identity of the existing SAME-child observable,
not a new arbitrary shape model or an assumed integration field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.ActualSlots
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.CutSlot
open WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.SlotQuotient
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
  {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
  {n r:ℕ}(D:MulticurveCutData n r)(st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
  (M g:ℕ)(hConnected:D.ConnectedWithin Finset.univ)
  (hEuler:(∑v,D.genus v)+r+1=g+D.components)(hLarge:M+2<g)

/-- Physical SLOT k! is introduced separately at every actual root.
Every compatible labelled pattern is present, including both loop germs. -/
def patternCarrierObservable (R:ℝ)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
    (t:CutModuli (W0:=W0) (D:=D) S st) : ℝ≥0∞ :=
  ∑c:Fin D.components,if hroot:legitimateRoot D M c then
    (((slotCount D c).factorial:ℝ≥0∞)⁻¹)*
      ∑p:SlotPattern (slotCount D c),
        ∑_lab:PatternFibre D c (legitimateExterior D M g hConnected hEuler hLarge c hroot) p,
          componentFibre W0 S D st R j f hf c t
  else 0

theorem patternCarrierObservable_eq (R:ℝ)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f) :
    patternCarrierObservable W0 S D st M g hConnected hEuler hLarge R j f hf=
      carrierObservable W0 S D st M R j f hf := by
  funext t
  apply Finset.sum_congr rfl
  intro c _hc
  by_cases hroot:legitimateRoot D M c
  · simp only [dite_eq_left hroot,ite_eq_left hroot]
    exact actual_pattern_value_eq D c
      (legitimateExterior D M g hConnected hEuler hLarge c hroot) _
  · simp only [dite_eq_right hroot,ite_eq_right hroot]

theorem measurable_patternCarrierObservable (R:ℝ)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f) :
    Measurable (patternCarrierObservable W0 S D st M g hConnected hEuler hLarge R j f hf) := by
  rw [patternCarrierObservable_eq]
  exact measurable_carrierObservable W0 S D st M R j f hf

theorem patternCarrierObservable_invariant (R:ℝ)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f) :
    InvariantObservable W0 S D st
      (patternCarrierObservable W0 S D st M g hConnected hEuler hLarge R j f hf) := by
  rw [patternCarrierObservable_eq]
  exact carrierObservable_invariant W0 S D st M R j f hf

end WP.V5.ActualSlots
