import Papers.WP.Proof.Local.TwoCarrierTypedChild.Objects

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedChild
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.CutSupport WP.V5.GenuineChildCut WP.V5.ActualSupportFunctor
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  {n r : ℕ} (D : MulticurveCutData n r) (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c))

/-- Actual separate component Borel producers give the joint two-child
observable's Borel property without an arbitrary measurable root choice. -/
theorem measurable_typedPairObservable (M k1 k2:ℕ)(h a:Fin 2→ℕ) (R S : ℝ) (j k : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q) :
    Measurable (typedPairObservable W0 S0 D st M k1 k2 h a R S j k f hf q hq):=by
  apply Finset.measurable_sum
  intro roots _hroots
  by_cases he : Condition D M k1 k2 h a roots
  · simp only [he,ite_true]
    exact (measurable_componentFibre W0 S0 D st R j f hf (roots 0)).mul
      (measurable_componentFibre W0 S0 D st S k q hq (roots 1))
  · simp only [he,ite_false]
    exact measurable_const


end WP.V5.Stage1.PairTypedChild
