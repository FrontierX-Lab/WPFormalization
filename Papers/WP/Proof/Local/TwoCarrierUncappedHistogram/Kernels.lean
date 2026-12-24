import Papers.WP.Proof.Local.TwoCarrierCoupledRootBudget.Kernels
import Papers.WP.Proof.Local.TwoCarrierHistogram.Empty
import Papers.WP.Proof.Local.TwoCarrierHistogram.Kernel

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.PairUncappedHist
open WP.External WP.Critical WP.V5.Local WP.V5.RawFibre WP.V5.GenuineChildCut
open WP.V5.SourceUnbox WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.FullJointMatching WP.V5.Stage1.PairHistogram
open WP.V5.Stage1.TwoCarrierExactWP WP.V5.Stage1.PairRootBudget
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)

/-- Literal printed two-root histogram kernel with ONLY stable connected
Euler constraints. Neither window root cap remains in this definition. -/
def uncappedHistogramKernel {r k1 k2:ℕ}(g:ℕ)(p:SlotPattern (k1+k2))
    (e:Fin r≃Fin (Fintype.card p.Edge))(h:Fin (Fintype.card (Vertex p)+1)→ℕ)
    (a:Fin (Fintype.card (Vertex p)+1)→₀ℕ)(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  if (∀v,WP.Stable (h v) ((twoRootSkeleton p e).degree v+a v)) ∧
      (twoRootSkeleton p e).Connected ∧ (∑v,h v)+r+1=g+(Fintype.card (Vertex p)+1) then
    histogramPositiveKernel F p e h a x R S hR hS j k hj hk f q else 0

def uncappedEmptyHistogramKernel {r k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(hp:p.blocks=∅)
    (h0 h1:ℕ)(a:Fin 2→₀ℕ)(e:Fin r≃Fin (Fintype.card (EmptyPair p)))(g:ℕ)(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  let h:Fin 2→ℕ:=fun i=>if i=0 then h0 else h1
  if (∀v:Fin 2,WP.Stable (h v) ((emptySkeleton p hp e).degree v+a v)) ∧
      (emptySkeleton p hp e).Connected ∧ (∑v:Fin 2,h v)+r+1=g+2 then
    WP.V5.Stage1.FullPairSource.emptyPositiveKernel F p hp h0 h1 (a 0) (a 1)
      (positiveLengthEquiv e.symm x) R S hR hS j k hj hk f q else 0

theorem exterior_labels_eq_histogram {n r k1 k2:ℕ}(g:ℕ)(p:SlotPattern (k1+k2))
    (e:Fin r≃Fin (Fintype.card p.Edge))(h:Fin (Fintype.card (Vertex p)+1)→ℕ)
    (cs:Fin n→Fin (Fintype.card (Vertex p)+1))(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    uncappedPositiveKernel F g p (h,cs) e x R S hR hS j k hj hk f q=
    uncappedHistogramKernel F g p e h (cutCuspHistogram cs) x R S hR hS j k hj hk f q:=by
  have hb (v):((twoRootSkeleton p e).cutData h cs).boundaryCount v=
      (twoRootSkeleton p e).degree v+cutCuspHistogram cs v:=by
    rw [CutSkeleton.boundaryCount_cuspHistogram,Nat.add_comm]
  have he:CutAdmissible (g:=g) ((twoRootSkeleton p e).cutData h cs)↔
      ((∀v,WP.Stable (h v) ((twoRootSkeleton p e).degree v+cutCuspHistogram cs v)) ∧
       (twoRootSkeleton p e).Connected ∧ (∑v,h v)+r+1=g+(Fintype.card (Vertex p)+1)):=by
    unfold CutAdmissible
    simp only [hb]
    rfl
  unfold uncappedPositiveKernel uncappedHistogramKernel
  split_ifs with h0 h1 h1
  · exact independent_kernel_eq_histogram F p e h x R S hR hS j k hj hk f q cs
  · exact False.elim (h1 (he.mp h0))
  · exact False.elim (h0 (he.mpr h1))
  · rfl

theorem empty_labels_eq_histogram {n r k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(hp:p.blocks=∅)
    (h0 h1:ℕ)(cs:Fin n→Fin 2)(e:Fin r≃Fin (Fintype.card (EmptyPair p)))(g:ℕ)(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    uncappedEmptyKernel F p hp h0 h1 cs e g x R S hR hS j k hj hk f q=
    uncappedEmptyHistogramKernel F p hp h0 h1 (cutCuspHistogram cs) e g x R S hR hS j k hj hk f q:=by
  have hb (v:Fin 2):(emptyNominalCut p hp e h0 h1 cs).boundaryCount v=
      (emptySkeleton p hp e).degree v+cutCuspHistogram cs v:=by
    change ((emptySkeleton p hp e).cutData (fun i:Fin 2=>if i=0 then h0 else h1) cs).boundaryCount v=_
    rw [CutSkeleton.boundaryCount_cuspHistogram,Nat.add_comm]
  have he:CutAdmissible (g:=g) (emptyNominalCut p hp e h0 h1 cs)↔
      ((∀v:Fin 2,WP.Stable (if v=0 then h0 else h1)
        ((emptySkeleton p hp e).degree v+cutCuspHistogram cs v)) ∧
       (emptySkeleton p hp e).Connected ∧ (∑v:Fin 2,if v=0 then h0 else h1)+r+1=g+2):=by
    unfold CutAdmissible
    simp only [hb]
    rfl
  unfold uncappedEmptyKernel uncappedEmptyHistogramKernel
  dsimp only
  split_ifs with hleft hright hright
  · rfl
  · exact False.elim (hright (he.mp hleft))
  · exact False.elim (hleft (he.mpr hright))
  · rfl

end WP.V5.Stage1.PairUncappedHist
