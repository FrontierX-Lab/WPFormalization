import Papers.WP.Proof.Local.ActualCutRootWP.IdentifiedSum
import Papers.WP.Proof.Critical.TrueCutExpectation.Catalogue

/-! The finite T.orbit TYPE is used only as a numerical isomorphism
catalogue. Actual geometric roots/curves stay in their original Window;
no T.orbitMem or weak cut-realization identification is inferred. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.CutRootWP
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.RootedWindows
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicCusps
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H)
  (T:MulticurveTopology.{u,v,w,z} G H) (hcA:CompleteAmbient A)
  {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (S:ClassicalBorderedSlices W0)
  {g n r:ℕ}
  (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (hg:WP.Stable g n) (W:ℝ)
local instance classifiedDiscrete (X:G.Moduli g n (fun _=>0)) :
    DiscreteTopology (chosenSourceLift (A.model g n X).surface).group:=source_lift_discrete (A.model g n X).surface _
local instance classifiedFree (X:G.Moduli g n (fun _=>0)) :
    IsCancelSMul (chosenSourceLift (A.model g n X).surface).group ℍ:=source_lift_free (A.model g n X).surface _

/-- Literal NN full-support fibres of ALL actual ordered cut roots. -/
def actualOrderedRootSum (R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ≥0∞)
    (X:G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  ∑'a:OrderedRoot (A.model g n X) (hcA g n X) (chosenSourceLift (A.model g n X).surface) (beta X) r W,
    orderedRootNN (A.model g n X) (hcA g n X) (SB.regularity g n hg X)
      (chosenSourceLift (A.model g n X).surface) (beta X) R j f a

/-- The family is a previously produced full actual family for each
numerical representative, chosen before all tuple tests. This intermediate
consumer adds no paper bound or law hypothesis. -/
theorem actual_ordered_roots_classified
    (F:∀o:T.Orbit g n r,∀p:ActualPoint A hcA beta (T.cut o) W,
      PieceTuple (G:=G) (T.cut o) (actualLengths A hcA beta (T.cut o) W p).val)
    (hF:∀o,PointwiseReindexedFamily A hcA beta (T.cut o) W W0 S (T.cut_stable o) (F o))
    (R:ℝ) (hR:0≤R) (j:ℕ) (f:(Fin j→PSL2)→ℝ≥0∞) (hf:Measurable f)
    (X:G.Moduli g n (fun _=>0)) :
    actualOrderedRootSum (SB:=SB) A hcA beta hg W (r:=r) R j f X=
      ∑o:T.Orbit g n r,trueShapeSum A hcA beta (T.cut o) W W0 S (T.cut_stable o) (F o)
        (carrierObservable W0 S (T.cut o) (T.cut_stable o) (NativeRootBudget.rootCap R j) R j f hf) X := by
  unfold actualOrderedRootSum
  rw [ENNReal.tsum_sigma']
  unfold trueShapeSum
  conv_rhs=>rw [←tsum_fintype (L:=SummationFilter.unconditional _),ENNReal.tsum_comm]
  apply tsum_congr
  intro sigma
  conv_rhs=>rw [tsum_fintype]
  obtain ⟨o,ho,huniq⟩:=WP.V5.Stage1.TrueCutExpectation.exists_unique_catalogue A T hcA X (beta X) sigma
  rw [Finset.sum_eq_single o]
  · rw [dite_eq_left ho]
    exact actual_window_root_sum_eq_observable A hcA W0 S (T.cut o) W beta (T.cut_stable o) hg (F o)
      ⟨X,sigma,ho⟩ (hF o) R hR j f hf
  · intro p _hp hpo
    exact dite_eq_right (fun hp=>hpo (huniq p hp))
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ o))

end WP.V5.CutRootWP
