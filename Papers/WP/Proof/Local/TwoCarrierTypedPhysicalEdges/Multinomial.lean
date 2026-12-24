import Papers.WP.Proof.Local.TwoCarrierTypedPhysicalEdges.Types
import Papers.WP.Proof.Local.TwoCarrierHistogram.Multinomial

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.PairTypedEdges
open WP.V5.GenuineChildCut WP.External WP.Critical WP.V5.Local WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.SourceUnbox WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.FullJointMatching
open WP.V5.Stage1.PairHistogram WP.V5.Stage1.FullPairAdmissible WP.V5.Stage1.PairFixedTypes
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)

/-- Original individually labelled cusps, filtered by BOTH ordered
carrier types, have exactly the printed root/exterior multinomial. -/
theorem typed_exterior_cusp_multinomial {n r k1 k2:ℕ}(g M:ℕ)(p:SlotPattern (k1+k2))
    (e:Fin r≃Fin (Fintype.card p.Edge))(h:Fin (Fintype.card (Vertex p)+1)→ℕ)
    (tg ta:Fin 2→ℕ)(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∑cs:Fin n→Fin (Fintype.card (Vertex p)+1),
      if Matches ((twoRootSkeleton p e).cutData h cs) (selectedRoots p) tg ta then
        admissiblePositiveKernel F g M p (h,cs) e x R S hR hS j k hj hk f q else 0)=
    ∑a∈Finset.finsuppAntidiag (Finset.univ:Finset (Fin (Fintype.card (Vertex p)+1))) n,
      ((n.factorial:ℝ≥0∞)/
        (((a (selectedRoots p 0)).factorial:ℝ≥0∞)*((a (selectedRoots p 1)).factorial:ℝ≥0∞)*
          ∏v∈(Finset.univ.erase (selectedRoots p 0)).erase (selectedRoots p 1),((a v).factorial:ℝ≥0∞)))*
      (if ExteriorTypes p h a tg ta then
        histogramAdmissiblePositiveKernel F g M p e h a x R S hR hS j k hj hk f q else 0):=by
  simp_rw [exterior_matches,admissible_kernel_eq_histogram]
  have hh:=complete_cusp_histogram_NN n (Fintype.card (Vertex p)+1)
    (fun a=>if ExteriorTypes p h a tg ta then
      histogramAdmissiblePositiveKernel F g M p e h a x R S hR hS j k hj hk f q else 0)
  simpa only [two_root_factorial_product] using hh

/-- The b=0 histogram count keeps its TWO genuine root coordinates,
including zero cusp counts and all independent genus allocations. -/
theorem typed_empty_cusp_multinomial {n r k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(he:p.blocks=∅)
    (h0 h1:ℕ)(e:Fin r≃Fin (Fintype.card (EmptyPair p)))(tg ta:Fin 2→ℕ)
    (g M:ℕ)(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∑cs:Fin n→Fin 2,
      if Matches (@emptyNominalCut n r k1 k2 p he e h0 h1 cs) (fun i:Fin 2=>i) tg ta then
        emptyAdmissiblePositiveKernel F p he h0 h1 cs e g M x R S hR hS j k hj hk f q else 0)=
    ∑a∈Finset.finsuppAntidiag (Finset.univ:Finset (Fin 2)) n,
      ((n.factorial:ℝ≥0∞)/(((a 0).factorial:ℝ≥0∞)*((a 1).factorial:ℝ≥0∞)))*
      (if EmptyTypes h0 h1 a tg ta then
        emptyHistogramAdmissibleKernel F p he h0 h1 a e g M x R S hR hS j k hj hk f q else 0):=by
  simp_rw [empty_matches,empty_admissible_eq_histogram]
  have hh:=complete_cusp_histogram_NN n 2
    (fun a=>if EmptyTypes h0 h1 a tg ta then
      emptyHistogramAdmissibleKernel F p he h0 h1 a e g M x R S hR hS j k hj hk f q else 0)
  simpa only [Fin.prod_univ_two] using hh

end WP.V5.Stage1.PairTypedEdges
