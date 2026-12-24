import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSmallProjection

/-! Labels are one-Lipschitz for the subsequential limit of graph distances.
The proof uses the graph distance to the extra point before taking limits. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
open WP.V5.Brownian.TangentCoding Mark OddBridge

section Finite
variable {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m)
local notation "C" => originalPlaneLabelledTreeContour hm q
local notation "L" => FiniteLabelledContour.contour (C)
local notation "Z" => planeLabelPath hm (scale m) q

private theorem finite_sub (x y : I) :
    (Z) x - (Z) y ≤ slotDistance hm q x y + 2 * scale m := by
  let u := (L).corner (slot m x).val
  let v := (L).corner (slot m y).val
  have ht : (L).successorGraph.dist (some u) none ≤
      (L).successorGraph.dist (some u) (some v) + (L).successorGraph.dist (some v) none :=
    (C).repointed_successorGraph_connected.dist_triangle
  have hl : (L).label u - (L).label v ≤ (L).successorGraph.dist (some u) (some v) := by
    have hu := (L).successorGraph_dist_point u
    have hv := (L).successorGraph_dist_point v
    omega
  have hr : ((L).label u : ℝ) - (L).label v ≤ (L).successorGraph.dist (some u) (some v) := by
    exact_mod_cast hl
  have hx := (abs_le.mp (slot_label_error hm q x)).2
  have hy := (abs_le.mp (slot_label_error hm q y)).1
  change (Z) x - scale m * (L).label u ≤ scale m at hx
  change -scale m ≤ (Z) y - scale m * (L).label v at hy
  change _ ≤ scale m * (L).successorGraph.dist (some u) (some v) + _
  linarith only [hx, hy, mul_le_mul_of_nonneg_left hr (scale_pos m).le]

end Finite

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure Boltzmann.Triple}

theorem ae_label_le (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    ∀ᵐ w ∂μ.toMeasure, ∀ s t : I, w.1.2 s - w.1.2 t ≤ w.2 (s, t) := by
  filter_upwards [ae_approximating_triples hφ hμ] with w hw
  obtain ⟨m, q, hm, ht⟩ := hw
  have htop := (tendsto_add_atTop_nat 1).comp hm
  have hd := tendstoUniformly_slotDistance (q := q) (hm := fun n => Nat.succ_pos (m n))
    htop ht.snd_nhds
  intro s t
  have hev (r : I) : Continuous (fun z : C(I, ℝ) => z r) := by fun_prop
  have h₁ := (hev s).continuousAt.tendsto.comp ht.fst_nhds.snd_nhds
  have h₂ := (hev t).continuousAt.tendsto.comp ht.fst_nhds.snd_nhds
  have h₃ := (hd.tendsto_at (s, t)).add ((markScale_tendsto.comp htop).const_mul 2)
  rw [mul_zero, add_zero] at h₃
  exact le_of_tendsto_of_tendsto' (h₁.sub h₂) h₃
    (fun n => finite_sub (Nat.succ_pos (m n)) (q n) s t)

theorem ae_limit_comm (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    ∀ᵐ w ∂μ.toMeasure, ∀ s t : I, w.2 (s, t) = w.2 (t, s) := by
  filter_upwards [ae_approximating_triples hφ hμ] with w hw
  obtain ⟨m, q, hm, ht⟩ := hw
  have htop := (tendsto_add_atTop_nat 1).comp hm
  exact limit_comm (tendstoUniformly_slotDistance (q := q) (hm := fun n => Nat.succ_pos (m n))
    htop ht.snd_nhds)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
