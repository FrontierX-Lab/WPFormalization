import Papers.WP.Proof.Local.FullTwoCarrierMatching.Catalogue
import Papers.WP.Proof.Local.TwoCarrierExactWP.Catalogue

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal BigOperators
universe u v w z
namespace WP.V5.Stage1.EmptyPairPool
open WP.External WP.V5.Stage1.RootedMatchingIndex WP.V5.Stage1.FullJointMatching
open WP.V5.Stage1.TwoCarrierExactWP
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)
 {g n r:ℕ}(E:MulticurveCutData n r)

/-- Exact original whole-catalogue normalization for ALL component counts,
INCLUDING the two-vertex branch. The genuine unrealizable branch is zero;
no realization field or three-vertex condition is added. -/
theorem all_catalogue_admissible_weight
    (roots:Fin 2→Fin E.components)(value:ℝ≥0∞):
    (∑o:T.Orbit g n r,T.coefficient o*
      (∑'rho:Fin 2→Fin (T.cut o).components,
        ∑'_:RootedMatching (T.cut o) E rho roots,value))=
      if CutAdmissible (g:=g) E then value else 0 := by
  by_cases h:CutAdmissible (g:=g) E
  · rw [ite_eq_left h]
    exact actual_catalogue_ordered_root_weight_all T E h.1 h.2.1 h.2.2 roots value
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro o _ho
    have hz:(∑'rho:Fin 2→Fin (T.cut o).components,
        ∑'_:RootedMatching (T.cut o) E rho roots,value)=0:=by
      apply ENNReal.tsum_eq_zero.mpr
      intro rho
      let _ : IsEmpty (RootedMatching (T.cut o) E rho roots):=
        ⟨fun I=>h (cutAdmissible_of_actual T E o I.val)⟩
      exact tsum_empty
    rw [hz,mul_zero]

end WP.V5.Stage1.EmptyPairPool
