import Papers.WP.Proof.Local.TwoCarrierTypedPhysicalEdges.Ranks
import Papers.WP.Proof.Local.FullTwoCarrierPhysical.EmptyBound

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.PairTypedEdges
open WP.External WP.Critical WP.V5.Local WP.V5.GenuineChildCut WP.V5.RawFibre WP.V5.SourceUnbox
open WP.V5.Stage1.PairFixedTypes
open WP.V5.CutEdgeReindex WP.V5.Stage1.FullJointMatching WP.V5.Stage1.FullPairAdmissible
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)

/-- Exact complete b=0 edge-rank summation, retaining all independent
root genera, original cusp labels, and the original 1/r! once. -/
theorem typed_empty_edge_rank_allocation_sum (g M n B:ℕ){k1 k2:ℕ}(tg ta:Fin 2→ℕ)
    (W R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∑r∈Finset.range (B+1),(r.factorial:ℝ≥0∞)⁻¹*
      ∑'p:EmptyPatternIndex (k1+k2),∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
        ∑'e:Fin r≃Fin (Fintype.card (EmptyPair p.val)),
          ∫⁻x:PositiveLengths r,(if Matches (@emptyNominalCut n r k1 k2 p.val p.property e h0 h1 cs) (fun i:Fin 2=>i) tg ta then
            emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs e g M x R S hR hS j k hj hk f q else 0)*∏i,ENNReal.ofReal (x.val i)
              ∂positiveLengthMeasure.restrict (physicalBox r W))=
    ∑'p:EmptyPatternIndex (k1+k2),∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
      if Fintype.card (EmptyPair p.val)≤B then
        (∫⁻y:PositiveLengths (Fintype.card (EmptyPair p.val)),
          (if Matches (@emptyNominalCut n (Fintype.card (EmptyPair p.val)) k1 k2 p.val p.property (Equiv.refl _) h0 h1 cs) (fun i:Fin 2=>i) tg ta then
            emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs (Equiv.refl _) g M y R S hR hS j k hj hk f q else 0)*∏i,ENNReal.ofReal (y.val i)
              ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (EmptyPair p.val)) W)) else 0:=by
  calc
    _=∑r∈Finset.range (B+1),∑'p:EmptyPatternIndex (k1+k2),∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
        (r.factorial:ℝ≥0∞)⁻¹*(∑'e:Fin r≃Fin (Fintype.card (EmptyPair p.val)),
          ∫⁻x:PositiveLengths r,(if Matches (@emptyNominalCut n r k1 k2 p.val p.property e h0 h1 cs) (fun i:Fin 2=>i) tg ta then
            emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs e g M x R S hR hS j k hj hk f q else 0)*∏i,ENNReal.ofReal (x.val i)
              ∂positiveLengthMeasure.restrict (physicalBox r W)):=by
      apply Finset.sum_congr rfl
      intro r _hr
      simp only [ENNReal.tsum_mul_left]
    _=∑'p:EmptyPatternIndex (k1+k2),∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
        ∑r∈Finset.range (B+1),(r.factorial:ℝ≥0∞)⁻¹*(∑'e:Fin r≃Fin (Fintype.card (EmptyPair p.val)),
          ∫⁻x:PositiveLengths r,(if Matches (@emptyNominalCut n r k1 k2 p.val p.property e h0 h1 cs) (fun i:Fin 2=>i) tg ta then
            emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs e g M x R S hR hS j k hj hk f q else 0)*∏i,ENNReal.ofReal (x.val i)
              ∂positiveLengthMeasure.restrict (physicalBox r W)):=by
      rw [←Summable.tsum_finsetSum (L:=.unconditional _) (fun _ _=>ENNReal.summable)]
      apply tsum_congr
      intro p
      rw [←Summable.tsum_finsetSum (L:=.unconditional _) (fun _ _=>ENNReal.summable)]
      apply tsum_congr
      intro h0
      rw [←Summable.tsum_finsetSum (L:=.unconditional _) (fun _ _=>ENNReal.summable)]
      apply tsum_congr
      intro h1
      exact (Summable.tsum_finsetSum (L:=.unconditional _) (fun _ _=>ENNReal.summable)).symm
    _=_:=by
      apply tsum_congr
      intro p
      apply tsum_congr
      intro h0
      apply tsum_congr
      intro h1
      apply tsum_congr
      intro cs
      simpa only [tsum_fintype,empty_matches] using typed_empty_edge_rank_sum F g M B p.val p.property h0 h1 cs tg ta
        W R S hR hS j k hj hk f q

/-- Oversize no-exterior patterns have zero original admissible weight,
so the original bounded r-sum loses no term when the indicator is removed. -/
theorem typed_empty_bounded_rank_integrals (g M n:ℕ){k1 k2:ℕ}(tg ta:Fin 2→ℕ)
    (W R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∑r∈Finset.range (2*(M+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
      ∑'p:EmptyPatternIndex (k1+k2),∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
        ∑'e:Fin r≃Fin (Fintype.card (EmptyPair p.val)),
          ∫⁻x:PositiveLengths r,(if Matches (@emptyNominalCut n r k1 k2 p.val p.property e h0 h1 cs) (fun i:Fin 2=>i) tg ta then
            emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs e g M x R S hR hS j k hj hk f q else 0)*∏i,ENNReal.ofReal (x.val i)
              ∂positiveLengthMeasure.restrict (physicalBox r W))=
    ∑'p:EmptyPatternIndex (k1+k2),∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
      ∫⁻y:PositiveLengths (Fintype.card (EmptyPair p.val)),
        (if Matches (@emptyNominalCut n (Fintype.card (EmptyPair p.val)) k1 k2 p.val p.property (Equiv.refl _) h0 h1 cs) (fun i:Fin 2=>i) tg ta then
            emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs (Equiv.refl _) g M y R S hR hS j k hj hk f q else 0)*∏i,ENNReal.ofReal (y.val i)
            ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (EmptyPair p.val)) W):=by
  rw [typed_empty_edge_rank_allocation_sum]
  apply tsum_congr
  intro p
  apply tsum_congr
  intro h0
  apply tsum_congr
  intro h1
  apply tsum_congr
  intro cs
  by_cases hh:Fintype.card (EmptyPair p.val)≤2*(M+2)
  · exact ite_eq_left hh
  · rw [ite_eq_right hh]
    symm
    have hz (y:PositiveLengths (Fintype.card (EmptyPair p.val))):=
      WP.V5.Stage1.FullPairPhysical.empty_kernel_zero_of_large_edge_count F p.val p.property (Equiv.refl _) h0 h1 cs g M
        (Nat.lt_of_not_ge hh) y R S hR hS j k hj hk f q
    simp only [hz,ite_self,zero_mul,lintegral_zero]

end WP.V5.Stage1.PairTypedEdges
