import Papers.WP.Proof.Local.TwoCarrierTypedChild.Disintegration
import Papers.WP.Proof.Local.TwoCarrierTypedChild.WindowObjects
import Papers.WP.Proof.Local.ActualPairShape.Pointwise

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.PairTypedChild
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
local instance typedWindowValuesDiscrete : DiscreteTopology (chosenSourceLift (A.model g n p.1).surface).group:=
  source_lift_discrete (A.model g n p.1).surface _
local instance typedWindowValuesFree : IsCancelSMul (chosenSourceLift (A.model g n p.1).surface).group ℍ:=
  source_lift_free (A.model g n p.1).surface _


open WP.V5.Stage1.PairShape

/-- ONE whole normally identified descriptor transports both actual
fibres AND their ordered type/slot filter to the original Window.
It does not replace physical geometry by matching numeric tags alone. -/
theorem typed_observable_eq_original_window
    (hF:PointwiseReindexedFamily A hcA beta D W W0 S0 st F)
    (M k1 k2:ℕ)(typeGenus typeCusps:Fin 2→ℕ)(R S:ℝ)(j k:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
    (q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q):
    typedPairObservable W0 S0 D st M k1 k2 typeGenus typeCusps R S j k f hf q hq
      (decode A hcA beta D W W0 S0 st F p)=
    typedWindowPairSum (A.model g n p.1) (hcA g n p.1) (SB.regularity g n hstable p.1)
      (chosenSourceLift (A.model g n p.1).surface) (beta p.1) M k1 k2 typeGenus typeCusps R S j k f q ⟨r,p.2.val⟩:=by
  obtain ⟨a,hIdent⟩:=hF p
  let e:(Fin 2→Fin (actualDescriptor A hcA beta D W p).components)≃(Fin 2→Fin D.components):=
    Equiv.piCongrRight (fun _=>a.vertexEquiv)
  unfold typedPairObservable typedWindowPairSum
  symm
  apply Fintype.sum_equiv e
  intro roots
  change (if Condition (actualDescriptor A hcA beta D W p) M k1 k2 typeGenus typeCusps roots then _ else 0)=
    if Condition D M k1 k2 typeGenus typeCusps (fun i=>a.vertexEquiv (roots i)) then _ else 0
  have he:=condition_isomorphism (actualDescriptor A hcA beta D W p) D a roots M k1 k2 typeGenus typeCusps
  by_cases ht:Condition (actualDescriptor A hcA beta D W p) M k1 k2 typeGenus typeCusps roots
  · rw [ite_eq_left ht,ite_eq_left (he.mp ht)]
    exact congrArg₂ (fun x y:ℝ≥0∞=>x*y)
      (componentFibre_eq_actual_component A hcA W0 S0 D W beta st hstable p a (F p)
        (roots 0) (hIdent (roots 0)) R j f hf).symm
      (componentFibre_eq_actual_component A hcA W0 S0 D W beta st hstable p a (F p)
        (roots 1) (hIdent (roots 1)) S k q hq).symm
  · rw [ite_eq_right ht,ite_eq_right (fun hh=>ht (he.mpr hh))]

end WP.V5.Stage1.PairTypedChild
