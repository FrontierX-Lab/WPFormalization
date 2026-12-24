import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSweepOptimal
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeCertifiedStep
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteContourProjectionInward

/-! Compatibility of the abstract radial argument with the two actual
metrics in any subsequential joint limit of the labelled trees. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter Set
open scoped unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
open WP.V5.Brownian.TangentCoding Mark

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure Boltzmann.Triple}

private theorem end_slot {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m) :
    slotDistance hm q 0 1 = 0 := by
  let L := (originalPlaneLabelledTreeContour hm q).contour
  have he := L.periodic 0
  rw [show L.size = 2 * m from originalPlaneSpatialContour_duration q] at he
  rw [zero_add] at he
  have h₀ : (slot m 0).val = 0 := by
    change ⌊((2 * m : ℕ) : ℝ) * 0⌋₊ = 0
    simp
  have h₁ : (slot m 1).val = 2 * m := by
    change ⌊((2 * m : ℕ) : ℝ) * 1⌋₊ = 2 * m
    rw [mul_one, Nat.floor_natCast]
  change scale m * (L.successorGraph.dist (some (L.corner (slot m 0).val))
    (some (L.corner (slot m 1).val)) : ℝ) = _
  rw [h₀, h₁, he, SimpleGraph.dist_self, Nat.cast_zero, mul_zero]

theorem ae_label_seam (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    ∀ᵐ w ∂μ.toMeasure, head w.1.2 1 = head w.1.2 0 := by
  filter_upwards [ae_approximating_triples hφ hμ, ae_label_le hφ hμ] with w h hl
  obtain ⟨m, q, hm, ht⟩ := h
  have hd := tendstoUniformly_slotDistance (q := q) (hm := fun n => Nat.succ_pos (m n))
    ((tendsto_add_atTop_nat 1).comp hm) ht.snd_nhds
  have h₀ : w.2 (0, 1) = 0 :=
    tendsto_nhds_unique (hd.tendsto_at (0, 1))
      (tendsto_const_nhds.congr fun _ => (end_slot _ _).symm)
  have h₁ := hl 0 1
  have h₂ := hl 1 0
  rw [h₀] at h₁
  rw [limit_comm hd, h₀] at h₂
  have he (s : I) : head w.1.2 s = w.1.2 s := congrArg (fun z : C(I, ℝ) => z s)
    (restrict_extend w.1.2)
  exact (he 1).trans ((le_antisymm (sub_nonpos.mp h₂) (sub_nonpos.mp h₁)).trans (he 0).symm)

theorem ae_compatible (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    ∀ᵐ w ∂μ.toMeasure, ∃ g : Sweep.Geometry I, g.d = (fun x y => w.2 (x, y)) ∧
      g.D = (fun x y => dist (proj w x) (proj w y)) ∧ g.z = w.1.2 := by
  filter_upwards [ae_label_seam hφ hμ, ae_label_le hφ hμ, ae_limit_comm hφ hμ,
    ae_triple_geometry hφ hμ] with w he hl hs hg
  let inward (x y : I) (a : ℝ) (ha : 0 ≤ a) :
      ∃ u : I, dist (proj w x) (proj w u) ≤ a ∧
        dist (proj w u) (proj w y) ≤ max 0 (dist (proj w x) (proj w y) - a) := by
    obtain ⟨u, hu, hv⟩ := actual_finiteContour_inward_point 1 (head w.1.1) (head w.1.2)
      (head w.1.2).continuous he (proj w x) (proj w y) a ha
    obtain ⟨v, rfl⟩ := finiteCodeProjection_surjective 1 (head w.1.1) (head w.1.2) u
    exact ⟨v, hu, hv⟩
  exact ⟨⟨fun x y => w.2 (x, y), fun x y => dist (proj w x) (proj w y), w.1.2,
    hs, fun _ _ => dist_comm _ _, hg.1, hg.2.1, hl, inward⟩, rfl, rfl, rfl⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
