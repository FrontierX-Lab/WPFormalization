import Papers.WP.Proof.Local.ActualOrbitalOrderedNN.Ordered
import Papers.WP.Proof.Local.ActualFillingAreaCap.Record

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
open WP.V5.CarrierCut

include W0 h in
/-- An active actual record has at most floor(2T/pi)+2 original edges,
from its ACTUAL area/Euler and complete physical boundary catalogue. -/
theorem nonzero_record_edge_count (q:StarRecord B hc l beta) (f:ℝ→ℝ) (T:ℝ)
    (hn:(let P:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2))≠0) :q.catalogue.card≤⌊2*T/Real.pi⌋₊+2 :=by
  let Q:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
  obtain ⟨alpha,ha,_hTerm⟩:=Finset.exists_ne_zero_of_sum_ne_zero hn
  have hf:FullFilling Q.model Q.boundary alpha:=(Finset.mem_filter.mp ha).2
  have hl:Q.model.curves.length alpha≤T:=
    (Q.model.curves.mem_short T alpha).mp (Finset.mem_filter.mp ha).1
  have hm:=WP.V5.FillingAreaCap.record_fullFilling_complexity_le W0 B hc h l beta q alpha hf
  have hb:(Q.model.negativeEuler:ℝ)≤2*T/Real.pi:=
    hm.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num)) Real.pi_pos.le)
  have hfloor:Q.model.negativeEuler≤⌊2*T/Real.pi⌋₊:=Nat.le_floor hb
  have hcat:boundaryCatalogue B Q=q.catalogue:=
    record_catalogue B hc l q.catalogue q.simple q.disjoint beta q.root q.allIncident
  have hc:q.catalogue.card≤Q.model.boundaries:=by
    calc
      _=(boundaryCatalogue B Q).card:=congrArg Finset.card hcat.symm
      _≤(Finset.univ:Finset (Fin Q.model.boundaries)).card:=Finset.card_image_le
      _=Q.model.boundaries:=by simp
  have he:=Q.model.euler_eq
  omega

include W0 h in
/-- Exact actual ordered-root sum is zero beyond the original physical
cap; no ambient-dependent cut budget or supplied counting result. -/
theorem actual_ordered_root_zero_above_cap (r:ℕ) (f:ℝ→ℝ) (T:ℝ)
    (hr:⌊2*T/Real.pi⌋₊+2<r) :
    (∑'a:OrderedRoot B hc l beta r (2*T),ENNReal.ofReal (let P:=piece B hc l beta a.1 a.2.val
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2)))=0 :=by
  rw [universal_actual_ordered_root_tsum W0 B hc h l beta r f T]
  have hz:(∑'q:StarRecord B hc l beta,
      if q.catalogue.card=r then ENNReal.ofReal (let P:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2)) else 0)=0:=by
    apply ENNReal.tsum_eq_zero.mpr
    intro q
    by_cases hq:q.catalogue.card=r
    · rw [ite_eq_left hq]
      have hz0:(let P:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2))=0:=by
        by_contra hn
        have hb:=nonzero_record_edge_count W0 B hc h l beta q f T hn
        omega
      rw [hz0,ENNReal.ofReal_zero]
    · exact ite_eq_right hq
  rw [hz,mul_zero]

include W0 h in
/-- The ORIGINAL compact nonsimple NN statistic has the exact FINITE
actual ordered-cut formula, including r0 and ALL positive repetitions,
with genus/cusp-independent cutoff and exact inverse edge factorial. -/
theorem original_nonsimple_eq_finite_ordered_roots (f:ℝ→ℝ) (T:ℝ) (hf:∀x,0≤f x) :
    ENNReal.ofReal (nonsimpleOrbital B f T)=
      ∑r∈Finset.range (⌊2*T/Real.pi⌋₊+3),(r.factorial:ℝ≥0∞)⁻¹*
        ∑'a:OrderedRoot B hc l beta r (2*T),ENNReal.ofReal (let P:=piece B hc l beta a.1 a.2.val
      ∑alpha∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
        ∑nu∈Finset.Icc 1 ⌊T/P.model.curves.length alpha⌋₊,
          P.model.curves.length alpha*f ((nu:ℝ)*P.model.curves.length alpha)/
            Real.sinh ((nu:ℝ)*P.model.curves.length alpha/2)) :=by
  rw [original_nonsimple_eq_all_ordered_roots W0 B hc h l beta f T hf]
  apply tsum_eq_sum
  intro r hr
  have hb:⌊2*T/Real.pi⌋₊+2<r:=by
    have hn:¬r<⌊2*T/Real.pi⌋₊+3:=by simpa only [Finset.mem_range] using hr
    omega
  rw [actual_ordered_root_zero_above_cap W0 B hc h l beta r f T hb,mul_zero]

end WP.V5.OrbitalOrderedNN
