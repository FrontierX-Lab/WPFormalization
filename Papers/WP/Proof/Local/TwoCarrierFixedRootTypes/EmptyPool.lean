import Papers.WP.Proof.Local.TwoCarrierFixedRootTypes.Matching
import Papers.WP.Proof.Local.EmptyTwoCarrierPool.Pooled
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal BigOperators
universe u v w z
namespace WP.V5.Stage1.PairFixedTypes
open WP.External WP.V5.Local WP.V5.SourceUnbox
open WP.V5.Stage1.FullJointMatching WP.V5.Stage1.TwoCarrierExactWP
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H)
 {g n r k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(hp:p.blocks=∅)

/-- Exact fixed ordered root-type filtering in the NO-exterior
catalogue. Two genera, all original cusp labels and physical edge orders
remain independent until the filter is applied. -/
theorem fixed_types_empty_pooled (h a:Fin 2→ℕ)
    (weight:ℕ→ℕ→(Fin n→Fin 2)→(Fin r≃Fin (Fintype.card (EmptyPair p)))→ℝ≥0∞):
    (∑o:T.Orbit g n r,T.coefficient o*
      (∑'rho:Fin 2→Fin (T.cut o).components,
        ∑'M:EmptyMatching (T.cut o) (rho 0) (rho 1) p hp,
          if Matches (T.cut o) rho h a then
            weight ((T.cut o).genus (rho 0)) ((T.cut o).genus (rho 1)) M.1 M.2.1
          else 0))=
    ∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
      ∑'e:Fin r≃Fin (Fintype.card (EmptyPair p)),
        if CutAdmissible (g:=g) (@emptyNominalCut n r k1 k2 p hp e h0 h1 cs) then
          if Matches (@emptyNominalCut n r k1 k2 p hp e h0 h1 cs) (fun i:Fin 2=>i) h a then
            weight h0 h1 cs e else 0
        else 0:=by
  have he:=WP.V5.Stage1.EmptyPairPool.actual_empty_pooled_catalogue_exact (g:=g) (n:=n) T p hp
    (fun h0 h1 cs e=>if Matches (@emptyNominalCut n r k1 k2 p hp e h0 h1 cs) (fun i:Fin 2=>i) h a
      then weight h0 h1 cs e else 0)
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro o _ho
  apply congrArg (fun z:ℝ≥0∞=>T.coefficient o*z)
  apply tsum_congr
  intro roots
  apply tsum_congr
  intro M
  rw [←empty_matching_types (T.cut o) roots p hp M h a]

end WP.V5.Stage1.PairFixedTypes
