import Papers.WP.Proof.Local.ActualOverlapCover.Encoder
import Papers.WP.Proof.Local.JointTupleKernel.Borel
import Papers.WP.Proof.Local.CountedCarrierCollar.Sum

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups Classical ENNReal Pointwise
namespace WP.V5.Stage1.OverlapSpatial
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.FixedTuple WP.V5.Local.CosetUnfolding WP.V5.Local.FiberLocalization
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.BoundedCarrierCount
open WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.BoundedCodes
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.OverlapCover
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface)) {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (SP : SupportingPieceClassics B hc)

@[simp] theorem recordRootRegion_projection_iff (A W : ℝ)
    (Y : PhysicalBoundedCarrier B hc SP A W) (rho : ℝ) (x : PSL2) :
    frameProjection (starGroup B hc l beta h (carrierRecord B hc l beta SP Y.val)).val x∈
      CountedCollar.recordRootRegion B hc l beta h SP A W Y rho ↔
    infDist (x•UpperHalfPlane.I)
      (recordSurface B hc l (carrierRecord B hc l beta SP Y.val).catalogue
        (carrierRecord B hc l beta SP Y.val).simple (carrierRecord B hc l beta SP Y.val).disjoint
        beta (carrierRecord B hc l beta SP Y.val).root).domain≤rho:=Iff.rfl

private theorem readTuple_formula (Gamma : SurfaceGroup) (j : ℕ) (z : PSL2)
    (a : PrimitiveDeckTuple Gamma j) : readTuple Gamma j z a=(fun i=>z⁻¹*(a.val i : PSL2)*z):=rfl

private theorem double_window_sum (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ) (z w : PSL2)
    (F : (Fin j→PSL2)→(Fin j→PSL2)→ℝ≥0∞) (P Q : Prop) :
    (∑'a : PrimitiveDeckTuple Gamma j,∑'b : PrimitiveDeckTuple Gamma j,
      if z∈windowFrames Gamma R j a ∧ w∈windowFrames Gamma R j b ∧ P ∧ Q then
        F (readTuple Gamma j z a) (readTuple Gamma j w b) else 0)=
      if P∧Q then JointTupleKernel.rawJointTupleSum Gamma R j F z w else 0:=by
  by_cases hp : P
  · by_cases hq : Q
    · simp only [hp,hq,and_true,ite_true,JointTupleKernel.rawJointTupleSum,tupleSum,mem_univ]
      apply tsum_congr
      intro a
      by_cases ha : z∈windowFrames Gamma R j a
      · simp only [ha,true_and,indicator_apply,ite_true]
      · simp only [ha,false_and,indicator_apply,ite_false,tsum_zero]
    · simp only [hq,and_false,ite_false,tsum_zero]
  · simp only [hp,false_and,and_false,ite_false,tsum_zero]

/-- The actual code sum is EXACTLY the sum over ONE original bounded
carrier and TWO literal cosets of the same clipped two-root quotient kernel.
All ordered tuples/cosets are retained; no normalization is guessed. -/
theorem actual_code_sum_eq_clipped_coset_kernel (R : ℝ) (j : ℕ) (z w : PSL2)
    (F : (Fin j→PSL2)→(Fin j→PSL2)→ℝ≥0∞) :
    (∑'c : PairCode B hc h l beta SP R j,activeCodeWeight B hc h l beta SP z w F c)=
      ∑'Y : PhysicalBoundedCarrier B hc SP (overlapBudget R j) (overlapBudget R j),
        let H:=RecordProduct.recordSubgroup B hc h l beta SP Y.val
        let K:=(starGroup B hc l beta h (carrierRecord B hc l beta SP Y.val)).val
        let E:=CountedCollar.recordRootRegion B hc l beta h SP (overlapBudget R j) (overlapBudget R j) Y (R/2)
        ∑'q : Deck (sourceGroup B.surface h)⧸H,∑'r : Deck (sourceGroup B.surface h)⧸H,
          (E×ˢE).indicator (JointTupleKernel.quotientJointTupleSum K R j F)
            (frameProjection K ((q.out : PSL2)⁻¹*z),frameProjection K ((r.out : PSL2)⁻¹*w)):=by
  unfold PairCode PhysicalBoundedCarrier
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro Y
  simp_rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro q
  apply tsum_congr
  intro r
  let q0:=carrierRecord B hc l beta SP Y.val
  let S:=recordSurface B hc l q0.catalogue q0.simple q0.disjoint beta q0.root
  let K:=(starGroup B hc l beta h q0).val
  have hh:=double_window_sum K R j ((q.out : PSL2)⁻¹*z) ((r.out : PSL2)⁻¹*w) F
      (infDist ((q.out : PSL2)⁻¹•(z•UpperHalfPlane.I)) S.domain≤R/2)
      (infDist ((r.out : PSL2)⁻¹•(w•UpperHalfPlane.I)) S.domain≤R/2)
  simp only [readTuple_formula] at hh
  simpa only [activeCodeWeight,codeActive,codeReadout,indicator_apply,mem_prod,
    recordRootRegion_projection_iff,JointTupleKernel.quotientJointTupleSum_projection,
    K,S,q0,mul_smul] using hh

end WP.V5.Stage1.OverlapSpatial
