import Papers.WP.Proof.Local.ActualOrbitalOrderedNN.Records

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
universe u v u0 v0 w0
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.OrbitalOrderedNN
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.OrbitalPartition
open WP.V5.WindowRecords WP.V5.RootedWindows WP.V5.OrbitalWindow
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u0,v0} Psi}
  {H:HyperbolicCurveGeometry.{u0,v0,w0} G} {A:AmbientRealization H}
  {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
  (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface)) {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
/-- Generic actual ordering reindexing for arbitrary NN record weights.
No value identity, carrier probability or symmetry multiplicity is assumed. -/
theorem weighted_ordered_reindex (r:ℕ) (W:ℝ)
    (weight:StarRecord B hc l beta→ℝ≥0∞) :
    (∑'a:OrderedRoot B hc l beta r W,weight (canonicalRecord B hc l beta a))=
      ∑'q:StarRecord B hc l beta,
        if q.catalogue.card=r ∧ q.catalogue⊆B.curves.short W then
          (r.factorial:ℝ≥0∞)*weight q else 0 :=by
  calc
    _=∑'a:UnlabelledWindow B hc l beta r W,weight a.1:=
      (actualRootedWindowEquiv B hc l beta (r:=r) (W:=W)).tsum_eq
        (fun a:UnlabelledWindow B hc l beta r W=>weight a.1)
    _=∑'q:StarRecord B hc l beta,∑'_s:{s:Window B r W // windowCatalogue B s=q.catalogue},weight q:=
      ENNReal.tsum_sigma' _
    _= _ :=by
      apply tsum_congr
      intro q
      by_cases he:q.catalogue.card=r ∧ q.catalogue⊆B.curves.short W
      · rw [ite_eq_left he,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
          ←Nat.card_eq_fintype_card]
        have hcard:=actual_window_catalogue_fibre_card B ⟨q.catalogue,he.2,q.simple,q.disjoint⟩ he.1
        rw [hcard]
      · let :IsEmpty {s:Window B r W // windowCatalogue B s=q.catalogue}:=⟨by
          intro s
          apply he
          exact ⟨(congrArg Finset.card s.property).symm.trans (windowCatalogue_card B s.val),by
            rw [←s.property]
            exact window_catalogue_short B s.val⟩⟩
        rw [ite_eq_right he]
        simp

/-- Actual full filling orbital values agree under the canonical actual
ordered-root bijection. It consumes the proved whole-piece covariance. -/
theorem ordered_orbital_eq_canonical_record (r:ℕ) (W:ℝ)
    (a:OrderedRoot B hc l beta r W) (f:ℝ→ℝ) (T:ℝ) :
    ENNReal.ofReal (let P:=piece B hc l beta a.1 a.2.val
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2))=
      ENNReal.ofReal (∑alpha∈((recordPiece B hc l (canonicalRecord B hc l beta a).catalogue (canonicalRecord B hc l beta a).simple (canonicalRecord B hc l beta a).disjoint beta (canonicalRecord B hc l beta a).root).model.curves.short T).filter (FullFilling (recordPiece B hc l (canonicalRecord B hc l beta a).catalogue (canonicalRecord B hc l beta a).simple (canonicalRecord B hc l beta a).disjoint beta (canonicalRecord B hc l beta a).root).model (recordPiece B hc l (canonicalRecord B hc l beta a).catalogue (canonicalRecord B hc l beta a).simple (canonicalRecord B hc l beta a).disjoint beta (canonicalRecord B hc l beta a).root).boundary),
        ∑nu∈Finset.Icc 1 ⌊T/(recordPiece B hc l (canonicalRecord B hc l beta a).catalogue (canonicalRecord B hc l beta a).simple (canonicalRecord B hc l beta a).disjoint beta (canonicalRecord B hc l beta a).root).model.curves.length alpha⌋₊,
          (recordPiece B hc l (canonicalRecord B hc l beta a).catalogue (canonicalRecord B hc l beta a).simple (canonicalRecord B hc l beta a).disjoint beta (canonicalRecord B hc l beta a).root).model.curves.length alpha*f ((nu:ℝ)*(recordPiece B hc l (canonicalRecord B hc l beta a).catalogue (canonicalRecord B hc l beta a).simple (canonicalRecord B hc l beta a).disjoint beta (canonicalRecord B hc l beta a).root).model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*(recordPiece B hc l (canonicalRecord B hc l beta a).catalogue (canonicalRecord B hc l beta a).simple (canonicalRecord B hc l beta a).disjoint beta (canonicalRecord B hc l beta a).root).model.curves.length alpha/2)) :=by
  let value (a:OrderedRoot B hc l beta r W):ℝ:=(let P:=piece B hc l beta a.1 a.2.val
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2))
  let u:=toUnlabelled B hc l beta a
  have he:=congrArg value (fromUnlabelled_toUnlabelled B hc l beta a)
  have hv:=actual_window_orbital_over_record B hc l beta u.1 u.2.val u.2.property f T
  change value (fromUnlabelled B hc l beta u)=_ at hv
  exact congrArg ENNReal.ofReal (he.symm.trans hv)

include W0 h in
/-- Exact r! NN AH ordering law on the actual universal 2T physical window,
without a supplied shortlist/count/result or a tuple-fibre identity. -/
theorem universal_actual_ordered_root_tsum (r:ℕ) (f:ℝ→ℝ) (T:ℝ) :
    (∑'a:OrderedRoot B hc l beta r (2*T),ENNReal.ofReal (let P:=piece B hc l beta a.1 a.2.val
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2)))=
      (r.factorial:ℝ≥0∞)*∑'q:StarRecord B hc l beta,
        if q.catalogue.card=r then ENNReal.ofReal (let P:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2)) else 0 :=by
  let weight (q:StarRecord B hc l beta):ℝ≥0∞:=ENNReal.ofReal (let P:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2))
  have ho:(∑'a:OrderedRoot B hc l beta r (2*T),ENNReal.ofReal (let P:=piece B hc l beta a.1 a.2.val
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2)))=
      ∑'q:StarRecord B hc l beta,
        if q.catalogue.card=r ∧ q.catalogue⊆B.curves.short (2*T) then
          (r.factorial:ℝ≥0∞)*weight q else 0:=by
    calc
      _=∑'a:OrderedRoot B hc l beta r (2*T),weight (canonicalRecord B hc l beta a):=
        tsum_congr (fun a=>ordered_orbital_eq_canonical_record B hc l beta r (2*T) a f T)
      _= _ :=weighted_ordered_reindex B hc l beta r (2*T) weight
  rw [ho,←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro q
  change (if q.catalogue.card=r ∧ q.catalogue⊆B.curves.short (2*T) then
      (r.factorial:ℝ≥0∞)*weight q else 0)=
    (r.factorial:ℝ≥0∞)*(if q.catalogue.card=r then weight q else 0)
  by_cases hcard:q.catalogue.card=r
  · by_cases hshort:q.catalogue⊆B.curves.short (2*T)
    · simp only [hcard,hshort,and_self,ite_true]
    · have hz0:(let P:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2))=0:=by
        by_contra hn
        obtain ⟨_SP,hSP⟩:=WP.V5.FillingCarrierRecord.exists_actual_orbital_carrier_record W0 B hc h l beta
        exact hshort (hSP q f T hn).2
      have hz:weight q=0:=by
        change ENNReal.ofReal (let P:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2))=0
        rw [hz0,ENNReal.ofReal_zero]
      simp only [hcard,hshort,and_false,ite_false,ite_true,hz,mul_zero]
  · simp only [hcard,false_and,ite_false,mul_zero]

include W0 h in
/-- ORIGINAL nonsimple orbital statistic as the actual full ordered-cut
ALL-root AH sum with exact inverse edge factorial. Nonnegativity is only
for the NN version; actual geometry and finite support were proved earlier. -/
theorem original_nonsimple_eq_all_ordered_roots (f:ℝ→ℝ) (T:ℝ) (hf:∀x,0≤f x) :
    ENNReal.ofReal (nonsimpleOrbital B f T)=
      ∑'r:ℕ,(r.factorial:ℝ≥0∞)⁻¹*
        ∑'a:OrderedRoot B hc l beta r (2*T),ENNReal.ofReal (let P:=piece B hc l beta a.1 a.2.val
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2)) :=by
  let weight (q:StarRecord B hc l beta):ℝ≥0∞:=ENNReal.ofReal (let P:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2))
  have havg (r:ℕ):
      (r.factorial:ℝ≥0∞)⁻¹*(∑'a:OrderedRoot B hc l beta r (2*T),ENNReal.ofReal (let P:=piece B hc l beta a.1 a.2.val
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2)))=
        ∑'q:StarRecord B hc l beta,if q.catalogue.card=r then weight q else 0:=by
    rw [universal_actual_ordered_root_tsum W0 B hc h l beta r f T,
      ←mul_assoc,ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero r)
        (by exact ENNReal.natCast_ne_top _),one_mul]
  rw [original_nonsimple_eq_record_nn W0 B hc h l beta f T hf]
  change (∑'q,weight q)=_
  calc
    _=∑'q:StarRecord B hc l beta,∑'r:ℕ,if q.catalogue.card=r then weight q else 0:=by
      apply tsum_congr
      intro q
      simp
    _=∑'r:ℕ,∑'q:StarRecord B hc l beta,if q.catalogue.card=r then weight q else 0:=ENNReal.tsum_comm
    _= _ :=tsum_congr (fun r=>(havg r).symm)

end WP.V5.OrbitalOrderedNN
