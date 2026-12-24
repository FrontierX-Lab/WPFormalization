import Papers.WP.Proof.Local.NonannularPairPartition.Positive

/-! Source-facing positive second-moment identity at the SAME actual
surface, original finite support creator and literal NON statistic. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
universe u v w
namespace WP.V5.Stage1.NonannularPairPartition
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.SupportConjugation
open WP.V5.BoundedCodes WP.V5.Stage1.CoherentLift WP.V5.RawFibre WP.V5.OuterSigned
open WP.V5.Stage1.OverlapSpatial WP.V5.Stage1.GlobalPairWP

/-- The ORIGINAL actual nonnegative signed source statistic, not a
substitute NN law, splits its square into the SAME actual disjoint pair
observable and the exact physical overlap event. -/
theorem original_positive_source_square_partition
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
    {SB : SourceBundle A hc} {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j)
    (f : BorelWindowTest R j) (hpos : ∀a,0≤f.val a) :
    let B:=A.model g n X
    let SP:=FinitePrimitive.originalSupportingPieces B (hc g n X) (chosenSourceLift B.surface)
    (ENNReal.ofReal (sourceSigned B (hc g n X) (SB.regularity g n hs X) R j (extendWindowTest f.val)))^2=
      originalDisjointPairSum (SB:=SB) A hc hs R R j j
        (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (fun a=>ENNReal.ofReal (extendWindowTest f.val a)) X+
      sourceOverlapIntegral B (hc g n X) (SB.regularity g n hs X) SP R j
        (fun a b=>ENNReal.ofReal (extendWindowTest f.val a)*ENNReal.ofReal (extendWindowTest f.val b)):=by
  intro B SP
  obtain ⟨C,hC,hb⟩:=f.property.2
  have hExt (a) : 0≤extendWindowTest f.val a:=by
    unfold extendWindowTest
    split_ifs with ha
    · exact hpos ⟨a,ha⟩
    · rfl
  have hBound (a) : |extendWindowTest f.val a|≤C:=by
    simpa only [Real.norm_eq_abs] using extendWindowTest_bound f.val C hC
      (fun a=>by simpa only [Real.norm_eq_abs] using hb a) a
  have hposNN:=actual_positive_sourceSigned_eq_physical_carrier_sum B (hc g n X)
    (SB.regularity g n hs X) (chosenSourceLift B.surface) SP R hR j hj
    (extendWindowTest f.val) (measurable_extendWindowTest f.val f.property.1) hExt C hBound
  calc
    _=(∑'Y : CarrierImage B (hc g n X) SP,
      physicalCarrierFibre B (hc g n X) (SB.regularity g n hs X) SP R j
        (fun a=>ENNReal.ofReal (extendWindowTest f.val a)) Y)^2:=congrArg (fun x : ℝ≥0∞=>x^2) hposNN.2
    _=_:=original_source_carrier_square_partition A hc hs X R j _
      (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal

end WP.V5.Stage1.NonannularPairPartition
