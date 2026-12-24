import Papers.WP.Proof.Local.FullTwoCarrierPhysical.EmptyReindex

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.FullPairPhysical
open WP.External WP.Critical WP.V5.Local WP.V5.GenuineChildCut WP.V5.RawFibre WP.V5.SourceUnbox
open WP.V5.CutEdgeReindex WP.V5.Stage1.FullJointMatching WP.V5.Stage1.FullPairAdmissible
open WP.V5.Stage1.TwoCarrierExactWP WP.V5.Stage1.JointPositiveKernel

open WP.V5.Stage1.PairKernelUpper
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}

/-- The original r! and ALL actual edge counts cancel exactly once for
one joint pattern/allocation. No multiple-rank upper estimate is substituted. -/
theorem empty_kernel_edge_rank_sum (F : FibreFamily G)
    (g M B : ℕ) {n k1 k2 : ℕ} (p : FullSlotPattern (k1+k2))(he:p.blocks=∅)
    (h0 h1:ℕ)(cs:Fin n→Fin 2)
    (W R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∑r∈Finset.range (B+1),(r.factorial : ℝ≥0∞)⁻¹*
      (∑e : Fin r≃Fin (Fintype.card (EmptyPair p)),
        ∫⁻x : PositiveLengths r,emptyAdmissiblePositiveKernel F p he h0 h1 cs e g M x R S hR hS j k hj hk f q*
          ∏i,ENNReal.ofReal (x.val i)
          ∂positiveLengthMeasure.restrict (physicalBox r W)))=
      if Fintype.card (EmptyPair p)≤B then
        (∫⁻y : PositiveLengths (Fintype.card (EmptyPair p)),
          emptyAdmissiblePositiveKernel F p he h0 h1 cs (Equiv.refl _) g M y R S hR hS j k hj hk f q*
            ∏i,ENNReal.ofReal (y.val i)
            ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (EmptyPair p)) W)) else 0:=by
  calc
    _=(∑r∈Finset.range (B+1),(r.factorial : ℝ≥0∞)⁻¹*
        (∑e : Fin r≃Fin (Fintype.card (EmptyPair p)),
          ∫⁻x : PositiveLengths r,
            emptyAdmissiblePositiveKernel F p he h0 h1 cs (Equiv.refl _) g M (positiveLengthEquiv e.symm x)
              R S hR hS j k hj hk f q * ∏i,ENNReal.ofReal (x.val i)
              ∂positiveLengthMeasure.restrict (physicalBox r W))):=by
      apply Finset.sum_congr rfl
      intro r _hr
      congr 1
      apply Finset.sum_congr rfl
      intro e _he
      apply lintegral_congr_ae
      filter_upwards [] with x
      exact congrArg (fun v : ℝ≥0∞=>v*∏i,ENNReal.ofReal (x.val i))
        (empty_kernel_physical_reindex F p he e h0 h1 cs g M x R S hR hS j k hj hk f q)
    _=_:=physical_edge_rank_sum B (Fintype.card (EmptyPair p)) W
      (fun y=>emptyAdmissiblePositiveKernel F p he h0 h1 cs (Equiv.refl _) g M y R S hR hS j k hj hk f q)

end WP.V5.Stage1.FullPairPhysical
