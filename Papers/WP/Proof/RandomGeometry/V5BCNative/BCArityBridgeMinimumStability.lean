import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra

/-! Stability of approximate minimum times of continuous traversal paths. -/

noncomputable section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace WP.V5.Brownian.BC

/-- Uniformly convergent paths and vanishing minimization error force the selected times
to converge to the unique minimum time of the limiting path. -/
theorem tendsto_approximate_path_minimizers {K ι : Type*} [MetricSpace K] [CompactSpace K]
    {F : Filter ι} (f : ι → C(K, ℝ)) (g : C(K, ℝ)) (h : Tendsto f F (𝓝 g))
    (u : ι → K) (v : K) (e : ι → ℝ) (he : Tendsto e F (𝓝 0))
    (hUnique : ∀ x : K, x ≠ v → g v < g x)
    (hApprox : ∀ᶠ i in F, ∀ x : K, f i (u i) ≤ f i x + e i) :
    Tendsto u F (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let E : Set K := {x | ε ≤ dist x v}
  have hE : IsCompact E :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  by_cases hNe : E.Nonempty
  · obtain ⟨w, hw, hMin⟩ := hE.exists_isMinOn hNe g.continuous.continuousOn
    have hwv : w ≠ v := by
      intro hEq
      change ε ≤ dist w v at hw
      rw [hEq, dist_self] at hw
      exact (not_le.mpr hε) hw
    let δ := (g w - g v) / 4
    have hδ : 0 < δ := by dsimp [δ]; linarith [hUnique w hwv]
    have hClose := (Metric.tendsto_nhds.mp h) δ hδ
    have hError := (Metric.tendsto_nhds.mp he) δ hδ
    filter_upwards [hClose, hError, hApprox] with i hi hei ha
    by_contra! hOutside
    have hLow : g w ≤ g (u i) := hMin hOutside
    rw [dist_eq_norm] at hi
    rw [Real.dist_eq, sub_zero] at hei
    have hOne : |f i (u i) - g (u i)| < δ := by
      exact ((ContinuousMap.norm_coe_le_norm (f i - g) (u i)).trans_lt hi : _)
    have hTwo : |f i v - g v| < δ := by
      exact ((ContinuousMap.norm_coe_le_norm (f i - g) v).trans_lt hi : _)
    have hA := ha v
    have hδ4 : 4 * δ = g w - g v := by dsimp [δ]; ring
    linarith [neg_abs_le (f i (u i) - g (u i)), le_abs_self (f i v - g v),
      le_abs_self (e i)]
  · have hEmpty : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hNe
    exact Eventually.of_forall fun i => by
      by_contra! hOutside
      have hx : u i ∈ E := hOutside
      simp [hEmpty] at hx

end WP.V5.Brownian.BC
