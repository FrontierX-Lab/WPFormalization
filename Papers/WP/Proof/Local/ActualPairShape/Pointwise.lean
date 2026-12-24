import Papers.WP.Proof.Local.DisjointSourceWindow.Source
import Papers.WP.Proof.Local.OrderedPairCut.Integration

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.PairShape
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.CutSupport WP.V5.BoundedCodes WP.V5.ActualSupportFunctor WP.V5.GenuineChildCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  {g n r : ℕ} (D : MulticurveCutData n r) (W : ℝ)
  (beta : ∀X : G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group)
  (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c)) (hstable : WP.Stable g n)
  (F : ∀p : ActualPoint A hcA beta D W,
    PieceTuple (G:=G) D (actualLengths A hcA beta D W p).val)
  (p : ActualPoint A hcA beta D W)
local instance sourceLiftDiscrete : DiscreteTopology (chosenSourceLift (A.model g n p.1).surface).group:=
  source_lift_discrete (A.model g n p.1).surface _
local instance sourceLiftFree : IsCancelSMul (chosenSourceLift (A.model g n p.1).surface).group ℍ:=
  source_lift_free (A.model g n p.1).surface _


open scoped BigOperators

private theorem finite_sum_indicator {alpha : Type z} [Fintype alpha]
    (P : alpha→Prop) (v : alpha→ℝ≥0∞) :
    (∑a,if P a then v a else 0)=∑a : {a // P a},v a.val:=by
  classical
  rw [←Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter P) (by intro a;simp) v


/-- ONE full actual descriptor isomorphism transports the entire two-root
observable, both actual NN kernels, ordered eligibility, loops and seams.
The normally identified actual family is consumed, not assumed as a new field. -/
theorem pairObservable_eq_actual_window_pair_sum
    (hF : PointwiseReindexedFamily A hcA beta D W W0 S0 st F)
    (M : ℕ) (R S : ℝ) (j k : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k→PSL2)→ℝ≥0∞) (hq : Measurable q) :
    OrderedPairCut.pairObservable W0 S0 D st M R S j k f hf q hq
      (decode A hcA beta D W W0 S0 st F p)=
    GlobalPairWindows.windowPairSum (A.model g n p.1) (hcA g n p.1) (SB.regularity g n hstable p.1)
      (chosenSourceLift (A.model g n p.1).surface) (beta p.1) M R S j k f q ⟨r,p.2.val⟩:=by
  obtain ⟨a,hIdent⟩:=hF p
  have he (roots : Fin 2→Fin (actualDescriptor A hcA beta D W p).components) :
      PairCutCover.Eligible (actualDescriptor A hcA beta D W p) M roots ↔
        PairCutCover.Eligible D M (fun i=>a.vertexEquiv (roots i)):=by
    constructor
    · exact DisjointTemplate.pair_eligible_transport a roots
    · intro hh
      have hx:=DisjointTemplate.pair_eligible_transport a.symm (fun i=>a.vertexEquiv (roots i)) hh
      change PairCutCover.Eligible (actualDescriptor A hcA beta D W p) M
        (fun i=>a.vertexEquiv.symm (a.vertexEquiv (roots i))) at hx
      simpa only [Equiv.symm_apply_apply] using hx
  let e : {roots : Fin 2→Fin (actualDescriptor A hcA beta D W p).components//
      PairCutCover.Eligible (actualDescriptor A hcA beta D W p) M roots}≃
      {roots : Fin 2→Fin D.components//PairCutCover.Eligible D M roots}:=
    Equiv.subtypeEquiv (Equiv.piCongrRight (fun _=>a.vertexEquiv)) he
  unfold OrderedPairCut.pairObservable
  rw [finite_sum_indicator,GlobalPairWindows.windowPairSum,tsum_fintype]
  symm
  apply Fintype.sum_equiv e
  intro roots
  exact congrArg₂ (fun x y : ℝ≥0∞=>x*y)
    (componentFibre_eq_actual_component A hcA W0 S0 D W beta st hstable p a (F p)
      (roots.val 0) (hIdent (roots.val 0)) R j f hf).symm
    (componentFibre_eq_actual_component A hcA W0 S0 D W beta st hstable p a (F p)
      (roots.val 1) (hIdent (roots.val 1)) S k q hq).symm

end WP.V5.Stage1.PairShape
