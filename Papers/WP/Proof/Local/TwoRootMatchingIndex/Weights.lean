import Papers.WP.Proof.Local.TwoRootMatchingIndex.Equivalence
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Exact original full-index normalization on the whole rooted matching
fibre, for both nonnegative and signed constant source weights. -/
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators ENNReal
namespace WP.V5.Stage1.RootedMatchingIndex
open WP.External
variable {n r : ℕ} (D E : MulticurveCutData n r)
  (rootsD : Fin 2→Fin D.components) (rootsE : Fin 2→Fin E.components)
  (hc : E.ConnectedWithin Finset.univ) (h3 : 3≤E.components)
  (I0 : RootedMatching D E rootsD rootsE)

include hc h3 I0 in
/-- The original coefficient cancels the COMPLETE rooted matching fibre,
including every allowed loop flip, with no additional factor2. -/
theorem rooted_matching_NN_weight (v : ℝ≥0∞) :
    (E.orientationStabilizerIndex : ℝ≥0∞)⁻¹*
      (∑'_I : RootedMatching D E rootsD rootsE,v)=v:=by
  let _ : Finite (RootedMatching D E rootsD rootsE):=finite_rooted_matching D E rootsD rootsE hc h3 I0
  let _ : Fintype (RootedMatching D E rootsD rootsE):=Fintype.ofFinite _
  have hcard : Fintype.card (RootedMatching D E rootsD rootsE)=E.orientationStabilizerIndex:=by
    rw [←Nat.card_eq_fintype_card]
    exact rooted_matching_card D E rootsD rootsE hc h3 I0
  have hn : (E.orientationStabilizerIndex : ℝ≥0∞)≠0:=by
    exact_mod_cast (ne_of_gt E.orientationStabilizerIndex_pos)
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard,
    ←mul_assoc,ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _),one_mul]

include hc h3 I0 in
/-- The same complete source matching normalization for signed weights. -/
theorem rooted_matching_real_weight (v : ℝ) :
    (E.orientationStabilizerIndex : ℝ)⁻¹*
      (∑'_I : RootedMatching D E rootsD rootsE,v)=v:=by
  let _ : Finite (RootedMatching D E rootsD rootsE):=finite_rooted_matching D E rootsD rootsE hc h3 I0
  let _ : Fintype (RootedMatching D E rootsD rootsE):=Fintype.ofFinite _
  have hcard : Fintype.card (RootedMatching D E rootsD rootsE)=E.orientationStabilizerIndex:=by
    rw [←Nat.card_eq_fintype_card]
    exact rooted_matching_card D E rootsD rootsE hc h3 I0
  have hn : (E.orientationStabilizerIndex : ℝ)≠0:=by
    exact_mod_cast (ne_of_gt E.orientationStabilizerIndex_pos)
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard,←mul_assoc,inv_mul_cancel₀ hn,one_mul]

end WP.V5.Stage1.RootedMatchingIndex
