import Papers.WP.Proof.Local.TwoRootWPProduct.FinitePi
import Papers.WP.Proof.Local.OrderedPairCut.Observable

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairWPProduct
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.CutSupport WP.V5.GenuineChildCut WP.V5.ActualSupportFunctor WP.V5.ActualSupportRegularity
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  {n r : ℕ} (D : MulticurveCutData n r) (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c))

/-- The literal existing full-support child fibre on ONE actual component
moduli coordinate. The marked model/slice map is the original one. -/
def componentSliceFibre (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (x : PositiveLengths r) (c : Fin D.components)
    (Y : G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)) : ℝ≥0∞:=
  totalActualFibre (pieceReference W0 D st c) R j f hf (zeroSlots D c)
    (moduliSlice (pieceReference W0 D st c) (cutLengthFace D x c)
      (((S0.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x c).nonnegative).symm Y))

theorem measurable_componentSliceFibre (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞)
    (hf : Measurable f) (x : PositiveLengths r) (c : Fin D.components) :
    Measurable (componentSliceFibre W0 S0 D st R j f hf x c):=by
  exact (measurable_totalActualFibre (pieceReference W0 D st c) R j f hf (zeroSlots D c)).comp
    ((measurable_moduliSlice _ _).comp
      (((S0.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x c).nonnegative).symm.measurable))

/-- The SAME full child-tuple kernel depends only on its own coordinate;
this is definitional equality of the actual existing maps. -/
theorem componentFibre_eq_slice (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞)
    (hf : Measurable f) (x : PositiveLengths r) (c : Fin D.components)
    (Y : PieceTuple (G:=G) D x.val) :
    componentFibre W0 S0 D st R j f hf c ⟨x,Y⟩=
      componentSliceFibre W0 S0 D st R j f hf x c (Y c):=rfl

end WP.V5.Stage1.PairWPProduct
