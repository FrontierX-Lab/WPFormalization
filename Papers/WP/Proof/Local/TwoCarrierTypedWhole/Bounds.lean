import Papers.WP.Proof.Local.TwoCarrierTypedPhysicalEdges.Source
import Papers.WP.Proof.Local.TwoCarrierWholePrinted.Whole

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.PairTypedWhole
open WP.External WP.Critical WP.V5.Local WP.V5.Local.CutSlot WP.V5.RawFibre WP.V5.GenuineChildCut
open WP.V5.SourceUnbox WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.FullJointMatching WP.V5.Stage1.PairHistogram
open WP.V5.Stage1.FullPairAdmissible
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)

theorem empty_first_degree {r k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(he:p.blocks=∅)
    (e:Fin r≃Fin (Fintype.card (EmptyPair p))):
    (emptySkeleton p he e).degree 0=k1:=by
  change Fintype.card (CarrierSide (@emptyNominalCut 0 r k1 k2 p he e 0 0
    (fun i:Fin 0=>Fin.elim0 i)) (0:Fin 2))=k1
  simpa only [Fintype.card_fin] using Fintype.card_congr
    (emptyFirstLab p he e 0 0 (fun i:Fin 0=>Fin.elim0 i)).symm

theorem empty_second_degree {r k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(he:p.blocks=∅)
    (e:Fin r≃Fin (Fintype.card (EmptyPair p))):
    (emptySkeleton p he e).degree 1=k2:=by
  change Fintype.card (CarrierSide (@emptyNominalCut 0 r k1 k2 p he e 0 0
    (fun i:Fin 0=>Fin.elim0 i)) (1:Fin 2))=k2
  simpa only [Fintype.card_fin] using Fintype.card_congr
    (emptySecondLab p he e 0 0 (fun i:Fin 0=>Fin.elim0 i)).symm

/-- Actual root caps make every oversized original root-slot inventory
zero; no extra range premise is needed in the final unboxing theorem. -/
theorem exterior_histogram_zero_of_large_slots {r k1 k2:ℕ}(g M:ℕ)(p:SlotPattern (k1+k2))
    (e:Fin r≃Fin (Fintype.card p.Edge))(h:Fin (Fintype.card (Vertex p)+1)→ℕ)
    (a:Fin (Fintype.card (Vertex p)+1)→₀ℕ)
    (hn:¬(k1∈Finset.range (M+3) ∧ k2∈Finset.range (M+3)))(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    histogramAdmissiblePositiveKernel F g M p e h a x R S hR hS j k hj hk f q=0:=by
  by_contra hz
  have hc:∀i:Fin 2,2*h (selectedRoots p i)+
      ((twoRootSkeleton p e).degree (selectedRoots p i)+a (selectedRoots p i))≤M+2:=by
    by_contra hn
    apply hz
    simp only [histogramAdmissiblePositiveKernel]
    split_ifs with hh
    · exact False.elim (hn hh.2.1)
    · rfl
  have h0:=hc 0
  have h1:=hc 1
  rw [first_degree] at h0
  rw [second_degree] at h1
  exact hn ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩

theorem empty_histogram_zero_of_large_slots {r k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(he:p.blocks=∅)
    (h0 h1:ℕ)(a:Fin 2→₀ℕ)(e:Fin r≃Fin (Fintype.card (EmptyPair p)))(g M:ℕ)
    (hn:¬(k1∈Finset.range (M+3) ∧ k2∈Finset.range (M+3)))(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    emptyHistogramAdmissibleKernel F p he h0 h1 a e g M x R S hR hS j k hj hk f q=0:=by
  by_contra hz
  have hc:∀i:Fin 2,2*(if i=0 then h0 else h1)+((emptySkeleton p he e).degree i+a i)≤M+2:=by
    by_contra hn
    apply hz
    simp only [emptyHistogramAdmissibleKernel]
    split_ifs with hh
    · exact False.elim (hn hh.2)
    · rfl
  have ha:=hc 0
  have hb:=hc 1
  rw [empty_first_degree] at ha
  rw [empty_second_degree] at hb
  exact hn ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩

end WP.V5.Stage1.PairTypedWhole
