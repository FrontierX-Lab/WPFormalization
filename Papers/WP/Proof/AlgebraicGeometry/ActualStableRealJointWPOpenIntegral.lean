import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOpenApproximate
/-! Local openness of an equidimensional differentiable map with discrete fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set MeasureTheory Module ContinuousLinearMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Degree

variable {r : ℕ}
local notation "E" => Fin r → ℝ


theorem on_compact {K : Set E} (hK : IsCompact K) {P : ℕ → E → Prop}
    (h : ∀ x ∈ K, ∀ᶠ p : ℕ × E in atTop ×ˢ 𝓝 x, P p.1 p.2) :
    ∀ᶠ n in atTop, ∀ x ∈ K, P n x := by
  apply hK.induction_on (p := fun s => ∀ᶠ n in atTop, ∀ x ∈ s, P n x)
  · simp
  · exact fun _ _ hst ht => ht.mono fun n hn x hx => hn x (hst hx)
  · intro s t hs ht
    filter_upwards [hs,ht] with n hn hm x hx
    exact hx.elim (hn x) (hm x)
  · intro x hx
    obtain ⟨a,ha,b,hb,he⟩ := eventually_prod_iff.mp (h x hx)
    exact ⟨{y | b y},mem_nhdsWithin_of_mem_nhds hb,ha.mono fun _ hn _ hy => he hn hy⟩

theorem compact_limit {K : Set E} (hK : IsCompact K) {F : ℕ → E → ℝ} {f : E → ℝ}
    (hF : ∀ n, Continuous (F n)) (hf : Continuous f)
    (ht : ∀ x, Tendsto (fun p : ℕ × E => F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x))) :
    Tendsto (fun n => ∫ y in K, F n y) atTop (𝓝 (∫ y in K, f y)) := by
  have hb : ∀ᶠ n in atTop, ∀ x ∈ K, ‖F n x‖ < ‖f x‖ + 1 := by
    apply on_compact hK
    intro x _
    exact (ht x).norm.eventually_lt
      (((hf.norm.tendsto x).comp tendsto_snd).add_const 1) (lt_add_one _)
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖ + 1)
  · exact Eventually.of_forall fun n => (hF n).aestronglyMeasurable
  · filter_upwards [hb] with n hn
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact (hn x hx).le
  · exact (hf.norm.add continuous_const).continuousOn.integrableOn_compact hK
  · exact Eventually.of_forall fun x => (ht x).comp
      (tendsto_id.prodMk tendsto_const_nhds)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Degree
