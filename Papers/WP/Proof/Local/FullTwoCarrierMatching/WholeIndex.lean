import Papers.WP.Proof.Local.FullTwoCarrierMatching.FlipRigidity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal BigOperators
namespace WP.V5.Stage1.FullJointMatching
open WP.External WP.V5.CutMatching WP.V5.Stage1.PairCatalogue
open WP.V5.Stage1.RootedMatchingIndex
variable {n r:ℕ}(D E:MulticurveCutData n r)
 (hc:D.ConnectedWithin Finset.univ)(I0:D.Isomorphism E)
include hc I0

/-- Exact whole-match flip torsor, with the index of the ORIGINAL source
cut. No three-vertex assumption and no ordered-root stabilizer is inserted. -/
def wholeMatchingFlipEquiv:
    (D.Isomorphism E)≃{b:Fin r→Bool//D.FlipPreserves b}:=
  (wholeSymmEquiv D E).trans ((matchingAutEquiv I0.symm).trans (connectedAutFlipEquiv D hc))

/-- The complete full orientation index cancels actual whole matchings for
ANY connected cut. In particular the genuine two-root/no-exterior graph is
included, without discarding its allowed vertex-exchange flips. -/
theorem whole_matching_NN_weight_all (v:ℝ≥0∞):
    (D.orientationStabilizerIndex:ℝ≥0∞)⁻¹*(∑'_:D.Isomorphism E,v)=v := by
  let _ : Fintype (D.Isomorphism E):=Fintype.ofEquiv
    {b:Fin r→Bool//D.FlipPreserves b} (wholeMatchingFlipEquiv D E hc I0).symm
  have hcard:Fintype.card (D.Isomorphism E)=D.orientationStabilizerIndex:=by
    rw [←Nat.card_eq_fintype_card]
    exact Nat.card_congr (wholeMatchingFlipEquiv D E hc I0)
  have hn:(D.orientationStabilizerIndex:ℝ≥0∞)≠0:=by
    exact_mod_cast (ne_of_gt D.orientationStabilizerIndex_pos)
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard,←mul_assoc,
    ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _),one_mul]

/-- The same exact full-index normalization for signed weights. -/
theorem whole_matching_real_weight_all (v:ℝ):
    (D.orientationStabilizerIndex:ℝ)⁻¹*(∑'_:D.Isomorphism E,v)=v := by
  let _ : Fintype (D.Isomorphism E):=Fintype.ofEquiv
    {b:Fin r→Bool//D.FlipPreserves b} (wholeMatchingFlipEquiv D E hc I0).symm
  have hcard:Fintype.card (D.Isomorphism E)=D.orientationStabilizerIndex:=by
    rw [←Nat.card_eq_fintype_card]
    exact Nat.card_congr (wholeMatchingFlipEquiv D E hc I0)
  have hn:(D.orientationStabilizerIndex:ℝ)≠0:=by
    exact_mod_cast (ne_of_gt D.orientationStabilizerIndex_pos)
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard,←mul_assoc,
    inv_mul_cancel₀ hn,one_mul]

/-- Pool BOTH original root preimages first. Then the full source index
normalizes them exactly, including the two-vertex branch and root order. -/
theorem ordered_root_matching_NN_weight_all (rootsE:Fin 2→Fin E.components)(v:ℝ≥0∞):
    (D.orientationStabilizerIndex:ℝ≥0∞)⁻¹*
      (∑'rootsD:Fin 2→Fin D.components,∑'_:RootedMatching D E rootsD rootsE,v)=v := by
  rw [all_ordered_roots_matching_tsum D E rootsE (fun _=>v)]
  exact whole_matching_NN_weight_all D E hc I0 v

end WP.V5.Stage1.FullJointMatching
