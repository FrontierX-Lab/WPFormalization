import Papers.WP.Proof.Geometry.ConformalMetricConstruction.GeodesicLocalODE

noncomputable section
set_option autoImplicit false
open Filter Metric Set
open scoped ContDiff Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem continuous_ode_flow_inside_open_near {f : E → E} {U : Set E} {x₀ : E}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hf : ContDiffAt ℝ 1 f x₀) :
    ∃ r > 0, ∃ τ > 0, ∀ x ∈ ball x₀ r, ∃ α : ℝ → E, α 0 = x ∧
      ∀ t ∈ ball (0 : ℝ) τ, α t ∈ U ∧ HasDerivAt α (f (α t)) t := by
  obtain ⟨ε, hε, a, r, L, K, hr, hPicard⟩ := IsPicardLindelof.of_contDiffAt_one hf
  have hrR : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
  let B := closedBall x₀ (r : ℝ)
  let I := Icc ((0 : ℝ) - ε) (0 + ε)
  obtain ⟨α, hα, hC⟩ := (hPicard 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hBase : α (x₀, (0 : ℝ)) = x₀ := (hα x₀ (mem_closedBall_self hrR.le)).1
  have hOpen : B ×ˢ I ∈ 𝓝 (x₀, (0 : ℝ)) := by
    rw [nhds_prod_eq, Filter.prod_mem_prod_iff]
    exact ⟨closedBall_mem_nhds _ hrR, Icc_mem_nhds (by linarith) (by linarith)⟩
  have hC₀ : ContinuousAt α (x₀, 0) := hC.continuousAt hOpen
  have hNear : ∀ᶠ p in (𝓝 x₀ ×ˢ 𝓝 (0 : ℝ)), α p ∈ U := by
    rw [← nhds_prod_eq]
    exact hC₀.preimage_mem_nhds (hBase.symm ▸ hU.mem_nhds hx₀)
  obtain ⟨V, hV, W, hW, hMaps⟩ := eventually_prod_iff.mp hNear
  obtain ⟨r₁, hr₁, hV'⟩ := Metric.eventually_nhds_iff.mp hV
  obtain ⟨τ₁, hτ₁, hW'⟩ := Metric.eventually_nhds_iff.mp hW
  refine ⟨min r₁ (r : ℝ), lt_min hr₁ hrR, min τ₁ ε, lt_min hτ₁ hε, ?_⟩
  intro x hx
  have hxV : V x := hV' ((lt_min_iff.mp hx).1)
  have hxB : x ∈ B := mem_closedBall.mpr ((lt_min_iff.mp hx).2.le)
  refine ⟨fun t => α (x, t), (hα x hxB).1, ?_⟩
  intro t ht
  have htW : W t := hW' ((lt_min_iff.mp ht).1)
  have htE : t ∈ Ioo ((0 : ℝ) - ε) (0 + ε) := by
    rw [← Real.ball_eq_Ioo]
    exact Metric.mem_ball.mpr ((lt_min_iff.mp (Metric.mem_ball.mp ht)).2)
  exact ⟨hMaps hxV htW, ((hα x hxB).2 t (Ioo_subset_Icc_self htE)).hasDerivAt
    (Icc_mem_nhds htE.1 htE.2)⟩

/-- A smooth vector field on an open coordinate domain has a common positive
solution time for initial vectors in any compact subset of that domain. The
solutions remain in the same coordinate domain. -/
theorem uniform_compact_local_ode {f : E → E} {U K : Set E} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    ∃ τ > 0, ∀ x ∈ K, ∃ α : ℝ → E, α 0 = x ∧
      ∀ t ∈ ball (0 : ℝ) τ, α t ∈ U ∧ HasDerivAt α (f (α t)) t := by
  classical
  rcases K.eq_empty_or_nonempty with h | hNE
  · exact ⟨1, zero_lt_one, fun x hx => False.elim (by rw [h] at hx; exact hx)⟩
  have hLocal (q : K) := continuous_ode_flow_inside_open_near hU (hKU q.property)
    ((hf q.val (hKU q.property)).contDiffAt (hU.mem_nhds (hKU q.property)))
  choose r hr τ hτ hLocalFlow using hLocal
  let V (q : K) := ball q.val (r q)
  have hCover : K ⊆ ⋃ q, V q := fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, mem_ball_self (hr _)⟩
  obtain ⟨s, hS⟩ := hK.elim_finite_subcover V (fun _ => isOpen_ball) hCover
  have hs : s.Nonempty := by
    obtain ⟨q, hq⟩ := hNE
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hS hq)
    exact ⟨i, (mem_iUnion.mp hi).1⟩
  obtain ⟨q₀, _, hMin⟩ := Finset.exists_min_image s τ hs
  refine ⟨τ q₀, hτ q₀, fun x hx => ?_⟩
  obtain ⟨q, hq⟩ := mem_iUnion.mp (hS hx)
  obtain ⟨hqS, hxV⟩ := mem_iUnion.mp hq
  obtain ⟨α, hα0, hα⟩ := hLocalFlow q x hxV
  exact ⟨α, hα0, fun t ht => hα t (ball_subset_ball (hMin q hqS) ht)⟩

end WP.V5.Geometry.ConformalNormal.MetricConstruction
