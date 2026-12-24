import Papers.WP.Proof.Local.OverlapStatistic.Event
import Papers.WP.Proof.Local.OverlapStatistic.Rearrange

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.OverlapStatistic
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.FixedTuple WP.V5.Local.SupportEvent WP.V5.Stage1.OverlapCover

private theorem tsum_predicate {alpha : Type w} (P : alpha→Prop) (F : alpha→ℝ≥0∞) :
    (∑'x : alpha,if P x then F x else 0)=∑'x : {a : alpha//P a},F x.val:=by
  let e : {a : alpha//P a}≃↥{a : alpha|P a}:=
    {toFun:=fun x=>⟨x.val,by simpa only [Set.mem_ofPred_eq] using x.property⟩
     invFun:=fun x=>⟨x.val,by simpa only [Set.mem_ofPred_eq] using x.property⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}
  have hh : (∑'x : alpha,if P x then F x else 0)=∑'x : ↥{a : alpha|P a},F x.val:=by
    simpa only [Set.indicator_apply,Set.mem_ofPred_eq] using (tsum_subtype {a : alpha|P a} F).symm
  exact hh.trans (e.tsum_eq (fun x : ↥{a : alpha|P a}=>F x.val)).symm

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (SP : SupportingPieceClassics B hc)

/-- Exact ORIGINAL physical carrier overlap partition at TWO original
frames. True single-valued physical support proves that every ordered tuple
pair is counted ONCE. Coincident carriers are included; no native decoder,
measurable carrier choice or missing multiplicity factor is assumed. -/
theorem physical_overlap_pair_tuple_partition (R : ℝ) (j : ℕ) (x y : PSL2)
    (f g : (Fin j→PSL2)→ℝ≥0∞) :
    (∑'Y : CarrierImage B hc SP,∑'Z : CarrierImage B hc SP,
      (if ¬Disjoint Y.val Z.val then 1 else 0)*
        tupleSum (sourceGroup B.surface h) R j (ambientPhysicalTupleSubset B hc h SP Y.val j) f x*
        tupleSum (sourceGroup B.surface h) R j (ambientPhysicalTupleSubset B hc h SP Z.val j) g y)=
    ∑'p : SourcePair B hc h SP R j x y,
      f (readTuple (sourceGroup B.surface h) j x p.val.1)*
        g (readTuple (sourceGroup B.surface h) j y p.val.2):=by
  unfold SourcePair
  let Gamma:=sourceGroup B.surface h
  let A:=PrimitiveDeckTuple Gamma j
  let F (Y : CarrierImage B hc SP) (a : A) : ℝ≥0∞:=
    if a∈ambientPhysicalTupleSubset B hc h SP Y.val j then
      (windowFrames Gamma R j a).indicator (fun z=>f (readTuple Gamma j z a)) x else 0
  let G (Z : CarrierImage B hc SP) (b : A) : ℝ≥0∞:=
    if b∈ambientPhysicalTupleSubset B hc h SP Z.val j then
      (windowFrames Gamma R j b).indicator (fun z=>g (readTuple Gamma j z b)) y else 0
  let C (a b : A) : ℝ≥0∞:=
    (windowFrames Gamma R j a).indicator (fun z=>f (readTuple Gamma j z a)) x*
      (windowFrames Gamma R j b).indicator (fun z=>g (readTuple Gamma j z b)) y
  have hTerm (a b : A) (Y Z : CarrierImage B hc SP) :
      (if ¬Disjoint Y.val Z.val then (1 : ℝ≥0∞) else 0)*F Y a*G Z b=
      if physicalWordSupport B hc h SP Y.val (fun i=>(a.val i : PSL2)) ∧
        physicalWordSupport B hc h SP Z.val (fun i=>(b.val i : PSL2)) ∧ ¬Disjoint Y.val Z.val then C a b else 0:=by
    have hMY : (a∈ambientPhysicalTupleSubset B hc h SP Y.val j) ↔
        physicalWordSupport B hc h SP Y.val (fun i=>(a.val i : PSL2)):=Iff.rfl
    have hMZ : (b∈ambientPhysicalTupleSubset B hc h SP Z.val j) ↔
        physicalWordSupport B hc h SP Z.val (fun i=>(b.val i : PSL2)):=Iff.rfl
    dsimp only [F,G,C]
    simp only [hMY,hMZ]
    by_cases hY : physicalWordSupport B hc h SP Y.val (fun i=>(a.val i : PSL2)) <;>
      by_cases hZ : physicalWordSupport B hc h SP Z.val (fun i=>(b.val i : PSL2)) <;>
      by_cases hd : Disjoint Y.val Z.val <;> simp [hY,hZ,hd]
  change (∑'Y : CarrierImage B hc SP,∑'Z : CarrierImage B hc SP,
    (if ¬Disjoint Y.val Z.val then (1 : ℝ≥0∞) else 0)*(∑'a,F Y a)*(∑'b,G Z b))=_
  rw [interaction_pair_tsum_expansion]
  simp_rw [hTerm,physical_overlap_carrier_indicator_sum]
  rw [←ENNReal.tsum_prod' (f:=fun p : A×A=>if physicalOverlapPair B hc h SP p then C p.1 p.2 else 0)]
  calc
    _=∑'p : A×A,if physicalOverlapPair B hc h SP p ∧
        x∈windowFrames Gamma R j p.1 ∧ y∈windowFrames Gamma R j p.2 then
        f (readTuple Gamma j x p.1)*g (readTuple Gamma j y p.2) else 0:=by
      apply tsum_congr
      intro p
      by_cases hp : physicalOverlapPair B hc h SP p <;>
        by_cases hx : x∈windowFrames Gamma R j p.1 <;>
        by_cases hy : y∈windowFrames Gamma R j p.2 <;>
          simp [C,hp,hx,hy,indicator_apply]
    _=_:=by
      simpa only [Gamma,A] using (tsum_predicate
        (fun p : A×A=>physicalOverlapPair B hc h SP p ∧
          x∈windowFrames Gamma R j p.1 ∧ y∈windowFrames Gamma R j p.2)
        (fun p : A×A=>f (readTuple Gamma j x p.1)*g (readTuple Gamma j y p.2)))

end WP.V5.Stage1.OverlapStatistic
