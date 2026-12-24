import Papers.WP.Proof.Local.PhysicalCarrierPairs.Dictionary

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.Stage1.PhysicalPairs
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.CarrierRootedCut WP.V5.BoundedCodes WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

/-- Zero fibres contribute zero even against an infinite NN interaction. -/
private theorem tsum_on_nonzero_factor {alpha : Type w} (F G : alpha→ℝ≥0∞) :
    (∑'x,F x*G x)=∑'x : {i : alpha //G i≠0},F x.val*G x.val:=by
  calc
    _=∑'x : alpha,if G x≠0 then F x*G x else 0:=by
      apply tsum_congr
      intro x
      by_cases hx : G x=0
      · simp only [hx,mul_zero,ne_eq,not_true_eq_false,ite_false]
      · simp only [hx,ne_eq,not_false_eq_true,ite_true]
    _=_:=by
      let e : {i : alpha//G i≠0}≃↥{i : alpha|G i≠0}:=
        {toFun:=fun x=>⟨x.val,by simpa only [Set.mem_ofPred_eq] using x.property⟩
         invFun:=fun x=>⟨x.val,by simpa only [Set.mem_ofPred_eq] using x.property⟩
         left_inv:=fun _=>rfl
         right_inv:=fun _=>rfl}
      have hh : (∑'x : alpha,if G x≠0 then F x*G x else 0)=
          ∑'x : ↥{i : alpha|G i≠0},F x.val*G x.val:=by
        simpa only [Set.indicator_apply,Set.mem_ofPred_eq] using
          (tsum_subtype {x : alpha|G x≠0} (fun x=>F x*G x)).symm
      exact hh.trans (e.tsum_eq (fun x : ↥{i : alpha|G i≠0}=>F x.val*G x.val)).symm

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface)) {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (SP : SupportingPieceClassics B hc)

/-- Arbitrary physical-image interactions are transported through the
EXISTING genuine active equivalence. All original carriers and all old star
records remain, with zero fibres handled correctly. This is pointwise on the
same surface; no moduli Borel-by-choice assertion is made. -/
theorem weighted_physical_carrier_sum_eq_star_records (R : ℝ) (hR : 0≤R) (j : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f)
    (K : Set B.surface.Point→ℝ≥0∞) :
    (∑'Y : CarrierImage B hc SP,K Y.val*physicalCarrierFibre B hc h SP R j f Y)=
      ∑'q : StarRecord B hc l beta,K (codeImage B hc l (starRawCode B hc l beta q))*
        starFibre B hc l beta h R j f q:=by
  let e:=physicalActiveCarrierEquiv B hc h l beta SP R hR j f hf
  calc
    _=∑'Y : PhysicalActiveCarrier B hc h SP R j f,
        K Y.val.val*physicalCarrierFibre B hc h SP R j f Y.val:=
      tsum_on_nonzero_factor _ _
    _=∑'Y : PhysicalActiveCarrier B hc h SP R j f,
        K (codeImage B hc l (starRawCode B hc l beta (e Y).val))*
          starFibre B hc l beta h R j f (e Y).val:=by
      apply tsum_congr
      intro Y
      exact congrArg₂ (fun S v=>K S*v)
        (physical_active_equiv_image B hc h l beta SP R hR j f hf Y).symm
        (physical_active_equiv_fibre B hc h l beta SP R hR j f hf Y).symm
    _=∑'q : ActiveStarRecord B hc h l beta R j f,
        K (codeImage B hc l (starRawCode B hc l beta q.val))*
          starFibre B hc l beta h R j f q.val:=e.tsum_eq
      (fun q : ActiveStarRecord B hc h l beta R j f=>
        K (codeImage B hc l (starRawCode B hc l beta q.val))*starFibre B hc l beta h R j f q.val)
    _=_:=(tsum_on_nonzero_factor
      (fun q : StarRecord B hc l beta=>K (codeImage B hc l (starRawCode B hc l beta q)))
      (starFibre B hc l beta h R j f)).symm

end WP.V5.Stage1.PhysicalPairs
