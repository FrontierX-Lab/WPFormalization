import Papers.WP.Proof.Local.TwoRootSlots.Labels
import Papers.WP.Proof.Local.OrderedPairCut.Observable

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
universe u v w
open MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairSlots
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.CutSupport WP.V5.GenuineChildCut WP.V5.ActualSupportFunctor
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  {n r : ℕ} (D : MulticurveCutData n r) (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c))
  (hc : D.ConnectedWithin Finset.univ)

/-- The literal TWO-child physical kernel averaged over BOTH complete
actual pattern/labelling fibres on SAME D. Shared seams keep the paired
physical germs from mutualSlotEquiv; neither root is assumed an all-edge star. -/
def pairPatternObservable (M : ℕ) (R S : ℝ) (j k : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q)
    (t : CutModuli (W0:=W0) (D:=D) S0 st) : ℝ≥0∞:=
  ∑roots : Fin 2→Fin D.components,if he : PairCutCover.Eligible D M roots then
    pairPatternValue D hc (roots 0) (roots 1)
      (fun hh=>by
        have heq : (0 : Fin 2)=1:=he.1 hh
        exact (by decide : (0 : Fin 2)≠1) heq)
      (componentFibre W0 S0 D st R j f hf (roots 0) t*
        componentFibre W0 S0 D st S k q hq (roots 1) t) else 0

/-- Both source slot factorials and complete actual pattern fibres are
proved for the SAME physical WP integrand. This does not reconstruct a
nominal joint skeleton or cancel the global edge/orientation factor. -/
theorem pairPatternObservable_eq (M : ℕ) (R S : ℝ) (j k : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q) :
    pairPatternObservable W0 S0 D st hc M R S j k f hf q hq=
      OrderedPairCut.pairObservable W0 S0 D st M R S j k f hf q hq:=by
  funext t
  unfold pairPatternObservable OrderedPairCut.pairObservable
  apply Finset.sum_congr rfl
  intro roots _hroots
  split_ifs with he
  · exact pairPatternValue_eq D hc (roots 0) (roots 1) _ _
  · rfl

end WP.V5.Stage1.PairSlots
