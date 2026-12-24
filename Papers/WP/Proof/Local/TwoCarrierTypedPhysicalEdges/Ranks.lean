import Papers.WP.Proof.Local.TwoCarrierTypedPhysicalEdges.Types
import Papers.WP.Proof.Local.FullTwoCarrierPhysical.EmptyRanks
import Papers.WP.Proof.Local.TwoRootKernelUpper.Physical

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.PairTypedEdges
open WP.External WP.Critical WP.V5.Local WP.V5.GenuineChildCut WP.V5.RawFibre WP.V5.SourceUnbox
open WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.FullJointMatching WP.V5.Stage1.FullPairAdmissible
open WP.V5.Stage1.PairFixedTypes WP.V5.Stage1.PairKernelUpper
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)

/-- Exact physical edge/r! normalization for one typed exterior code.
The type filter is unchanged by the true edge measure-preserving map. -/
theorem typed_exterior_edge_rank_sum (g M B:ℕ){n k1 k2:ℕ}(p:SlotPattern (k1+k2))
    (a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (tg ta:Fin 2→ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∑r∈Finset.range (B+1),(r.factorial:ℝ≥0∞)⁻¹*
      ∑e:Fin r≃Fin (Fintype.card p.Edge),
        ∫⁻x:PositiveLengths r,
          (if Matches ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p) tg ta then
            admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q else 0)*
          ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox r W))=
    if Fintype.card p.Edge≤B then
      (∫⁻y:PositiveLengths (Fintype.card p.Edge),
        (if ExteriorTypes p a.1 (cutCuspHistogram a.2) tg ta then
          admissiblePositiveKernel F g M p a (Equiv.refl _) y R S hR hS j k hj hk f q else 0)*
          ∏i,ENNReal.ofReal (y.val i)
            ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W)) else 0:=by
  by_cases ht:ExteriorTypes p a.1 (cutCuspHistogram a.2) tg ta
  · simpa only [exterior_matches,ht,ite_true] using
      admissible_kernel_edge_rank_sum F g M B p a W R S hR hS j k hj hk f q
  · simp only [exterior_matches,ht,ite_false,zero_mul,lintegral_zero,
      Finset.sum_const_zero,mul_zero,ite_self]

/-- The empty-complement sector has the SAME exact edge normalization;
the two roots remain ordered, with no additional factor one-half. -/
theorem typed_empty_edge_rank_sum (g M B:ℕ){n k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(he:p.blocks=∅)
    (h0 h1:ℕ)(cs:Fin n→Fin 2)(tg ta:Fin 2→ℕ)
    (W R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∑r∈Finset.range (B+1),(r.factorial:ℝ≥0∞)⁻¹*
      ∑e:Fin r≃Fin (Fintype.card (EmptyPair p)),
        ∫⁻x:PositiveLengths r,
          (if Matches (@emptyNominalCut n r k1 k2 p he e h0 h1 cs) (fun i:Fin 2=>i) tg ta then
            emptyAdmissiblePositiveKernel F p he h0 h1 cs e g M x R S hR hS j k hj hk f q else 0)*
          ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox r W))=
    if Fintype.card (EmptyPair p)≤B then
      (∫⁻y:PositiveLengths (Fintype.card (EmptyPair p)),
        (if EmptyTypes h0 h1 (cutCuspHistogram cs) tg ta then
          emptyAdmissiblePositiveKernel F p he h0 h1 cs (Equiv.refl _) g M y R S hR hS j k hj hk f q else 0)*
          ∏i,ENNReal.ofReal (y.val i)
            ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (EmptyPair p)) W)) else 0:=by
  by_cases ht:EmptyTypes h0 h1 (cutCuspHistogram cs) tg ta
  · simpa only [empty_matches,ht,ite_true] using
      WP.V5.Stage1.FullPairPhysical.empty_kernel_edge_rank_sum F g M B p he h0 h1 cs W R S hR hS j k hj hk f q
  · simp only [empty_matches,ht,ite_false,zero_mul,lintegral_zero,
      Finset.sum_const_zero,mul_zero,ite_self]

end WP.V5.Stage1.PairTypedEdges
