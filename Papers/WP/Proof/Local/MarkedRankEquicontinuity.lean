import Papers.WP.Proof.Local.MarkedBlockClock

/-! Uniform equicontinuity in probability at the actual vertex ranks. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def rankControl (N : ℕ) (η ε : ℝ) (t : FiniteTree) : Prop :=
  let w := ordinaryMarkedWordReadout t
  ∀ i j : ℕ, i < w.length → j < w.length → dist (rankTime w i) (rankTime w j) ≤ η →
    |rankValue N t i - rankValue N t j| ≤ ε

theorem original_child_rank_modulus {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N in atTop, ∃ G : Set FiniteTree,
      ChildLaw.conditionedChild N Gᶜ ≤ ENNReal.ofReal δ ∧
      ∀ t ∈ G, N ≤ (ordinaryMarkedWordReadout t).length ∧ rankControl N η ε t := by
  obtain ⟨J,A,hA,h⟩ := chainEvent_high _ hδ
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (641*A) by positivity)
    (by norm_num : (9/10:ℝ) < 1)
  have hb : 641 * (A * (9/10:ℝ)^k) ≤ ε := by
    rw [← mul_assoc, mul_comm]
    exact ((lt_div_iff₀ (by positivity)).mp hk).le
  refine ⟨rankWidth J k,rankWidth_pos J k,?_⟩
  filter_upwards [h,eventually_ge_atTop (32^k)] with N hn he
  obtain ⟨G,hg,hc⟩ := hn
  refine ⟨G,hg,fun t ht => ⟨(hc t ht).1,?_⟩⟩
  intro i j hi hj hij
  exact (chainEvent_rank hA.le (hc t ht).2.2 (hc t ht).2.1
    (Nat.le_log_of_pow_le (by decide) he) hi hj hij).trans hb

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
