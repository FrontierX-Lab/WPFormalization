import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.EmptyKernel
import Papers.WP.Proof.Local.FullTwoCarrierMatching.Histograms
import Papers.WP.Proof.Combinatorics.SkeletonSeries.Sides

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.PairHistogram
open WP.V5.GenuineChildCut
open WP.External WP.Critical WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre WP.V5.SourceUnbox
open WP.V5.Stage1.TwoCarrierExactWP WP.V5.Stage1.FullJointMatching
open WP.V5.Stage1.FullPairAdmissible WP.V5.Stage1.FullPairSource WP.V5.CutEdgeReindex
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)
 {n r k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(he:p.blocks=∅)
 (h0 h1:ℕ)(a:Fin 2→₀ℕ)(e:Fin r≃Fin (Fintype.card (EmptyPair p)))
 (g M:ℕ)(x:PositiveLengths r)(R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
 (f:BorelWindowTest R j)(q:BorelWindowTest S k)

/-- The no-complement branch in literal two-root histogram coordinates.
It retains both stable genera, Euler, connectivity and both root caps. -/
def emptyHistogramAdmissibleKernel:ℝ≥0∞:=
  let S0:=emptySkeleton p he e
  let h:Fin 2→ℕ:=fun v=>if v=0 then h0 else h1
  if ((∀v:Fin 2,WP.Stable (h v) (S0.degree v+a v)) ∧ S0.Connected ∧
      (∑v:Fin 2,h v)+r+1=g+2) ∧
      (∀v:Fin 2,2*h v+(S0.degree v+a v)≤M+2) then
    emptyPositiveKernel F p he h0 h1 (a 0) (a 1) (positiveLengthEquiv e.symm x)
      R S hR hS j k hj hk f q
  else 0

/-- True b=0 admissibility depends on the two original cusp histograms,
including zero counts. No genus or connectivity condition is suppressed. -/
theorem empty_admissible_eq_histogram (cs:Fin n→Fin 2):
    emptyAdmissiblePositiveKernel F p he h0 h1 cs e g M x R S hR hS j k hj hk f q=
      emptyHistogramAdmissibleKernel F p he h0 h1 (cutCuspHistogram cs) e g M x
        R S hR hS j k hj hk f q:=by
  have hb (v:Fin 2):(@emptyNominalCut n r k1 k2 p he e h0 h1 cs).boundaryCount v=
      (emptySkeleton p he e).degree v+cutCuspHistogram cs v:=by
    change ((emptySkeleton p he e).cutData (fun v:Fin 2=>if v=0 then h0 else h1) cs).boundaryCount v=_
    rw [CutSkeleton.boundaryCount_cuspHistogram,Nat.add_comm]
  have hg:
      (CutAdmissible (g:=g) (@emptyNominalCut n r k1 k2 p he e h0 h1 cs) ∧
        ∀v:Fin 2,2*(@emptyNominalCut n r k1 k2 p he e h0 h1 cs).genus v+
          (@emptyNominalCut n r k1 k2 p he e h0 h1 cs).boundaryCount v≤M+2) ↔
      (((∀v:Fin 2,WP.Stable (if v=0 then h0 else h1)
          ((emptySkeleton p he e).degree v+cutCuspHistogram cs v)) ∧
        (emptySkeleton p he e).Connected ∧
        (∑v:Fin 2,if v=0 then h0 else h1)+r+1=g+2) ∧
        ∀v:Fin 2,2*(if v=0 then h0 else h1)+
          ((emptySkeleton p he e).degree v+cutCuspHistogram cs v)≤M+2):=by
    unfold CutAdmissible
    simp only [hb]
    rfl
  unfold emptyAdmissiblePositiveKernel emptyHistogramAdmissibleKernel
  dsimp only
  split_ifs with hleft hright hright
  · rfl
  · exact False.elim (hright (hg.mp hleft))
  · exact False.elim (hleft (hg.mpr hright))
  · rfl

/-- Literal n!/(a0!a1!) for the genuine empty-complement branch. -/
theorem empty_admissible_cusp_multinomial:
    (∑cs:Fin n→Fin 2,emptyAdmissiblePositiveKernel F p he h0 h1 cs e g M x
      R S hR hS j k hj hk f q)=
    ∑a∈Finset.finsuppAntidiag (Finset.univ:Finset (Fin 2)) n,
      ((n.factorial:ℝ≥0∞)/(((a 0).factorial:ℝ≥0∞)*((a 1).factorial:ℝ≥0∞)))*
        emptyHistogramAdmissibleKernel F p he h0 h1 a e g M x R S hR hS j k hj hk f q:=by
  simp_rw [empty_admissible_eq_histogram]
  have h:=complete_cusp_histogram_NN n 2
    (fun a=>emptyHistogramAdmissibleKernel F p he h0 h1 a e g M x R S hR hS j k hj hk f q)
  simpa only [Fin.prod_univ_two] using h

end WP.V5.Stage1.PairHistogram
