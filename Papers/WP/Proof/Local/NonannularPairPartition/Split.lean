import Papers.WP.Proof.Local.OverlapStatistic.Integral
import Papers.WP.Proof.Local.GlobalDisjointPairWP.SourceLabels

/-! Exact second-moment partition at the actual physical carrier images.
No WP, second-moment estimate, or abstract interaction result is a field. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
universe u v w z
namespace WP.V5.Stage1.NonannularPairPartition

private theorem nn_sum_product_partition {alpha beta : Type*}
    (P : alpha→beta→Prop) (F : alpha→ℝ≥0∞) (G : beta→ℝ≥0∞) :
    (∑'a,F a)*(∑'b,G b)=
      (∑'a,∑'b,if P a b then F a*G b else 0)+
      (∑'a,∑'b,if ¬P a b then F a*G b else 0):=by
  classical
  calc
    _=∑'a,F a*(∑'b,G b):=ENNReal.tsum_mul_right.symm
    _=∑'a,∑'b,F a*G b:=tsum_congr (fun _=>ENNReal.tsum_mul_left.symm)
    _=∑'a : alpha,∑'b : beta,((if P a b then F a*G b else 0)+(if ¬P a b then F a*G b else 0)):=by
      apply tsum_congr
      intro a
      apply tsum_congr
      intro b
      by_cases hp : P a b <;> simp only [hp,not_true_eq_false,not_false_eq_true,
        ite_true,ite_false,add_zero,zero_add]
    _=_:=by simp only [ENNReal.tsum_add]

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.Representation WP.V5.Local.SupportConjugation WP.V5.Local.TupleIntegral
open WP.V5.BoundedCodes WP.V5.Stage1.OverlapStatistic WP.V5.Stage1.OverlapSpatial
open WP.V5.Stage1.GlobalPairWP WP.V5.Stage1.CoherentLift

/-- Product of the TWO actual full physical nonannular carrier sums is
exactly the disjoint-interior pair sum plus the literal original overlap
integral. Coincident carriers and shared seams retain their actual cases. -/
theorem physical_carrier_product_eq_disjoint_add_overlap
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (SP : SupportingPieceClassics B hc) (R : ℝ) (j : ℕ)
    (f g : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    (∑'Y : CarrierImage B hc SP,physicalCarrierFibre B hc h SP R j f Y)*
      (∑'Z : CarrierImage B hc SP,physicalCarrierFibre B hc h SP R j g Z)=
    (∑'Y : CarrierImage B hc SP,∑'Z : CarrierImage B hc SP,
      if Disjoint Y.val Z.val then
        physicalCarrierFibre B hc h SP R j f Y*physicalCarrierFibre B hc h SP R j g Z else 0)+
      sourceOverlapIntegral B hc h SP R j (fun a b=>f a*g b):=by
  rw [nn_sum_product_partition (fun Y Z : CarrierImage B hc SP=>Disjoint Y.val Z.val)]
  congr 1
  rw [←physical_overlap_statistic_eq_source_integral B hc h SP R j f g hf hg]
  apply tsum_congr
  intro Y
  apply tsum_congr
  intro Z
  by_cases hD : Disjoint Y.val Z.val <;>
    simp only [hD,not_true_eq_false,not_false_eq_true,ite_true,ite_false,zero_mul,one_mul]

/-- The exact physical partition at the original source's unique genuine
support creator. This links the current actual WP pair observable with the
existing literal overlap event before any asymptotic estimate is used. -/
theorem original_source_carrier_square_partition
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
    {SB : SourceBundle A hc} {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) (R : ℝ) (j : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f) :
    let B:=A.model g n X
    let SP:=FinitePrimitive.originalSupportingPieces B (hc g n X) (chosenSourceLift B.surface)
    (∑'Y : CarrierImage B (hc g n X) SP,
      physicalCarrierFibre B (hc g n X) (SB.regularity g n hs X) SP R j f Y)^2=
      originalDisjointPairSum (SB:=SB) A hc hs R R j j f f X+
        sourceOverlapIntegral B (hc g n X) (SB.regularity g n hs X) SP R j (fun a b=>f a*f b):=by
  intro B SP
  rw [pow_two]
  exact physical_carrier_product_eq_disjoint_add_overlap B (hc g n X)
    (SB.regularity g n hs X) SP R j f f hf hf

end WP.V5.Stage1.NonannularPairPartition
