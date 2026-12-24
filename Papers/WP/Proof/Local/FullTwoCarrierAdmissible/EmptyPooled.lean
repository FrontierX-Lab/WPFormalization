import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.EmptyKernel
import Papers.WP.Proof.Local.EmptyTwoCarrierPool.Pooled

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal
universe u v w z
namespace WP.V5.Stage1.FullPairAdmissible
open WP.V5.RawFibre
open WP.External WP.V5.Local WP.V5.Local.Joint WP.V5.Local.TupleIntegral
open WP.V5.GenuineChildCut WP.V5.SourceUnbox WP.V5.Stage1.FullJointMatching
open WP.V5.Stage1.FullPairSource WP.V5.Stage1.TwoCarrierExactWP
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)
 {n r k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(hEmpty:p.blocks=∅)
 (h0 h1:ℕ)(cs:Fin n→Fin 2)(e:Fin r≃Fin (Fintype.card (EmptyPair p)))
 (g B:ℕ)(x:PositiveLengths r)(R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
 (f:BorelWindowTest R j)(q:BorelWindowTest S k)

/-- The exact catalogue indicator is redundant only because the SAME
literal b=0 kernel already carries the original cut tests. -/
theorem empty_admissibility_guard:
    (if CutAdmissible (g:=g) (@emptyNominalCut n r k1 k2 p hEmpty e h0 h1 cs) then
      emptyAdmissiblePositiveKernel F p hEmpty h0 h1 cs e g B x R S hR hS j k hj hk f q else 0)=
      emptyAdmissiblePositiveKernel F p hEmpty h0 h1 cs e g B x R S hR hS j k hj hk f q:=by
  by_cases h:CutAdmissible (g:=g) (@emptyNominalCut n r k1 k2 p hEmpty e h0 h1 cs)
  · exact ite_eq_left h
  · have hh:¬(CutAdmissible (g:=g) (@emptyNominalCut n r k1 k2 p hEmpty e h0 h1 cs) ∧
        ∀i:Fin 2,2*(@emptyNominalCut n r k1 k2 p hEmpty e h0 h1 cs).genus i+
          (@emptyNominalCut n r k1 k2 p hEmpty e h0 h1 cs).boundaryCount i≤B+2):=fun hc=>h hc.1
    simp only [ite_eq_right h,emptyAdmissiblePositiveKernel,ite_eq_right hh]

/-- Exact actual b=0 catalogue with all independent genera, original cusp
labels and original physical edge orders, now with TRUE eligibility caps. -/
theorem actual_empty_admissible_pooled_exact
    {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H):
    (∑o:T.Orbit g n r,T.coefficient o*
      (∑'rho:Fin 2→Fin (T.cut o).components,
        ∑'N:EmptyMatching (T.cut o) (rho 0) (rho 1) p hEmpty,
          emptyAdmissiblePositiveKernel F p hEmpty ((T.cut o).genus (rho 0)) ((T.cut o).genus (rho 1))
            N.1 N.2.1 g B x R S hR hS j k hj hk f q))=
    ∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,∑'e:Fin r≃Fin (Fintype.card (EmptyPair p)),
      emptyAdmissiblePositiveKernel F p hEmpty h0 h1 cs e g B x R S hR hS j k hj hk f q:=by
  have h:=WP.V5.Stage1.EmptyPairPool.actual_empty_pooled_catalogue_exact (g:=g) (n:=n) T p hEmpty
    (fun a b cs e=>emptyAdmissiblePositiveKernel F p hEmpty a b cs e g B x R S hR hS j k hj hk f q)
  simpa only [empty_admissibility_guard] using h

end WP.V5.Stage1.FullPairAdmissible
