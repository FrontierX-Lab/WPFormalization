import Papers.WP.Proof.Critical.ShortConfigurationRecordingClusters

/-! One literal finite partition of the original tuple indices. Active
cluster weights do not duplicate any original primitive or physical period. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v
open scoped Classical BigOperators
namespace WP.V5.Stage1.ActualTupleCut
open Set Finset WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Critical.ShortConfiguration WP.FiniteIntersectionClusters
variable (B : BorderedGeometry.{u,v}) {r : ℕ} (Γ : Fin r→B.curves.Primitive)

theorem cluster_period_sum_eq (hi : Function.Injective Γ) (c : CurveCluster B Γ) :
    (∑γ∈clusterPrimitives B Γ c,B.curves.length γ)=
      ∑i∈members (traceFamily B Γ) c,B.curves.length (Γ i) := by
  rw [clusterPrimitives,Finset.sum_image]
  intro i _ j _ he
  exact hi he

theorem all_cluster_period_sum (hi : Function.Injective Γ) :
    (∑c : CurveCluster B Γ,∑γ∈clusterPrimitives B Γ c,B.curves.length γ)=
      ∑i,B.curves.length (Γ i) := by
  simp_rw [cluster_period_sum_eq B Γ hi]
  exact Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=Finset.univ)
    (g:=cluster (traceFamily B Γ)) (fun i _=>Finset.mem_univ _)
    (fun i=>B.curves.length (Γ i))

theorem active_cluster_period_sum_le (hi : Function.Injective Γ) :
    (∑a : ActiveCurveCluster B Γ,
      ∑γ∈clusterPrimitives B Γ a.val,B.curves.length γ)≤∑i,B.curves.length (Γ i) := by
  let f : CurveCluster B Γ→ℝ:=fun c=>∑γ∈clusterPrimitives B Γ c,B.curves.length γ
  calc
    _ = ∑c∈Finset.univ.image (Subtype.val : ActiveCurveCluster B Γ→CurveCluster B Γ),f c := by
      rw [Finset.sum_image]
      · rfl
      · intro a _ b _ hab
        exact Subtype.ext hab
    _ ≤ ∑c : CurveCluster B Γ,f c :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun c _ _=>Finset.sum_nonneg (fun γ _=>(B.curves.representative γ).period_pos.le))
    _ = _:=all_cluster_period_sum B Γ hi

end WP.V5.Stage1.ActualTupleCut
