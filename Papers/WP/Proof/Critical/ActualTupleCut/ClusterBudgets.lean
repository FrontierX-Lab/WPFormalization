import Papers.WP.Proof.Critical.ActualTupleCut.CatalogueArea
import Papers.WP.Proof.Critical.ActualTupleCut.ClusterWeights

/-! The actual cluster partition has a global area/Euler/slot budget. Formal
sides are summed before any ambient-shadow deduplication. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped Classical BigOperators ENNReal
namespace WP.V5.Stage1.ActualTupleCut
open Set Finset WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.FiniteIntersectionClusters FinitePrimitive
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface)) {r : ℕ} (Γ : Fin r→B.curves.Primitive)
  (hi : Function.Injective Γ)

include l in
theorem active_support_euler_sum_le (P : SupportingPieceClassics B hc)
    (L : ℝ) (hshort : ∀i,B.curves.length (Γ i)≤L) :
    Real.pi*((∑a : ActiveCurveCluster B Γ,
      (activeClusterSupport B Γ hc P hi a).piece.model.negativeEuler:ℕ):ℝ)≤(r:ℝ)*L := by
  have hlocal : ∀a : ActiveCurveCluster B Γ,
      Real.pi*((activeClusterSupport B Γ hc P hi a).piece.model.negativeEuler:ℝ)≤
        ∑γ∈clusterPrimitives B Γ a.val,B.curves.length γ := by
    intro a
    exact (supporting_catalogue_area_euler B hc l (clusterPrimitives B Γ a.val)
      (clusterPrimitives_nonempty B Γ a.val) (clusterPrimitives_preconnected B Γ a.val)
      (Or.inl (by rw [clusterPrimitives_card B Γ hi];exact a.property))
      (activeClusterSupport B Γ hc P hi a)).2.1
  calc
    _ = ∑a : ActiveCurveCluster B Γ,
        Real.pi*((activeClusterSupport B Γ hc P hi a).piece.model.negativeEuler:ℝ) := by
      rw [Nat.cast_sum,Finset.mul_sum]
    _ ≤ ∑a : ActiveCurveCluster B Γ,
        ∑γ∈clusterPrimitives B Γ a.val,B.curves.length γ := Finset.sum_le_sum (fun a _=>hlocal a)
    _ ≤ ∑i,B.curves.length (Γ i):=active_cluster_period_sum_le B Γ hi
    _ ≤ (r:ℝ)*L := by simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hshort i)

include l in
theorem active_support_formal_slots_le (P : SupportingPieceClassics B hc)
    (L : ℝ) (hshort : ∀i,B.curves.length (Γ i)≤L) :
    ((∑a : ActiveCurveCluster B Γ,
      (activeClusterSupport B Γ hc P hi a).piece.model.boundaries:ℕ):ℝ)≤
        (r:ℝ)*L/Real.pi+2*r := by
  have hlocal : ∀a : ActiveCurveCluster B Γ,
      (activeClusterSupport B Γ hc P hi a).piece.model.boundaries≤
        (activeClusterSupport B Γ hc P hi a).piece.model.negativeEuler+2 := by
    intro a
    have he:=(activeClusterSupport B Γ hc P hi a).piece.model.euler_eq
    omega
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun a _=>hlocal a)
  have hcard:=ActiveCurveCluster.card_le B Γ
  have hb : (∑a : ActiveCurveCluster B Γ,
      (activeClusterSupport B Γ hc P hi a).piece.model.boundaries)≤
      (∑a : ActiveCurveCluster B Γ,
        (activeClusterSupport B Γ hc P hi a).piece.model.negativeEuler)+2*r := by
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hs
    omega
  have he := active_support_euler_sum_le B hc l Γ hi P L hshort
  have he' : ((∑a : ActiveCurveCluster B Γ,
      (activeClusterSupport B Γ hc P hi a).piece.model.negativeEuler:ℕ):ℝ)≤
        (r:ℝ)*L/Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).mpr
    simpa only [mul_comm] using he
  have hb' := Nat.cast_le (α:=ℝ).mpr hb
  push_cast at hb'
  push_cast at he'
  push_cast
  linarith

theorem active_actual_perimeter_sum_le (L : ℝ)
    (hshort : ∀i,B.curves.length (Γ i)≤L) :
    (∑a : ActiveCurveCluster B Γ,
      boundaryLength (activeClusterSupport B Γ hc (originalSupportingPieces B hc l) hi a).piece.boundary)≤
        2*(r:ℝ)*L := by
  have hlocal : ∀a : ActiveCurveCluster B Γ,
      boundaryLength (activeClusterSupport B Γ hc (originalSupportingPieces B hc l) hi a).piece.boundary≤
        2*∑γ∈clusterPrimitives B Γ a.val,B.curves.length γ := by
    intro a
    exact originalSupportingPieces_boundaryLength_le B hc l (clusterPrimitives B Γ a.val)
      (clusterPrimitives_nonempty B Γ a.val) (clusterPrimitives_preconnected B Γ a.val)
      (Or.inl (by rw [clusterPrimitives_card B Γ hi];exact a.property))
  calc
    _ ≤ ∑a : ActiveCurveCluster B Γ,
        2*∑γ∈clusterPrimitives B Γ a.val,B.curves.length γ := Finset.sum_le_sum (fun a _=>hlocal a)
    _ = 2*(∑a : ActiveCurveCluster B Γ,
        ∑γ∈clusterPrimitives B Γ a.val,B.curves.length γ) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2*(∑i,B.curves.length (Γ i)):=mul_le_mul_of_nonneg_left (active_cluster_period_sum_le B Γ hi) (by norm_num)
    _ ≤ 2*(r:ℝ)*L := by
      have hs : (∑i,B.curves.length (Γ i))≤(r:ℝ)*L := by
        simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
          Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hshort i)
      nlinarith

end WP.V5.Stage1.ActualTupleCut
