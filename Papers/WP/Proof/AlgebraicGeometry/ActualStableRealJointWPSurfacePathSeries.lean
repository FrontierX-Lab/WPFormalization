import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiSmoothDisk

/-! Lifting analytic functions to continuous functions on a compact space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace WP.Analysis.PlanarRegularity.Beltrami

variable {E F K : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K]

variable {m : ℕ} (B : ContinuousMultilinearMap ℂ (fun _ : Fin m => E) F)

omit [CompactSpace K] [NormedSpace ℂ E] in
theorem eval_update [DecidableEq (Fin m)] (s : K) (f : Fin m → C(K, E))
    (i : Fin m) (g : C(K, E)) :
    (fun j => Function.update f i g j s) = Function.update (fun j => f j s) i (g s) :=
  Function.comp_update (fun h : C(K, E) => h s) f i g

def multi (K : Type) [TopologicalSpace K] :
    MultilinearMap ℂ (fun _ : Fin m => C(K, E)) C(K, F) where
  toFun f := ⟨fun s => B (fun j => f j s), B.cont.comp (continuous_pi fun j =>
    (f j).continuous)⟩
  map_update_add' f i a b := by
    ext s
    simp only [ContinuousMap.add_apply, ContinuousMap.coe_mk, eval_update, B.map_update_add]
  map_update_smul' f i c a := by
    ext s
    simp only [ContinuousMap.smul_apply, ContinuousMap.coe_mk, eval_update, B.map_update_smul]

theorem multi_bound (f : Fin m → C(K, E)) :
    ‖multi B K f‖ ≤ ‖B‖ * ∏ i, ‖f i‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  apply (B.le_opNorm (fun j => f j s)).trans
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (f i).norm_coe_le_norm s))
    (norm_nonneg _)

def operatorSeries (K : Type) [TopologicalSpace K] [CompactSpace K]
    (p : FormalMultilinearSeries ℂ E F) :
    FormalMultilinearSeries ℂ C(K, E) C(K, F) :=
  fun m => (multi (p m) K).mkContinuous ‖p m‖ (multi_bound (p m))

theorem radius_operator (K : Type) [TopologicalSpace K] [CompactSpace K]
    (p : FormalMultilinearSeries ℂ E F) :
    p.radius ≤ (operatorSeries K p).radius :=
  FormalMultilinearSeries.radius_le_of_le fun m =>
    (multi (p m) K).mkContinuous_norm_le (norm_nonneg _) (multi_bound (p m))

end WP.Analysis.PlanarRegularity.Beltrami
