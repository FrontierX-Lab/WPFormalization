import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOpenPositive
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


local notation "V" => Fin (r + 1) → ℝ
local notation "b" => Pi.basisFun ℝ (Fin (r + 1))

theorem image_nhds {K : Set V} (hK : IsCompact K) {x : V} (hx : K ∈ 𝓝 x)
    {f : V → V} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hd : ∀ y ∈ K, 0 ≤ (fderiv ℝ f y).det)
    (hs : ∃ᶠ y in 𝓝 x, (fderiv ℝ f y).det ≠ 0)
    (he : f x ∉ f '' frontier K) : f '' K ∈ 𝓝 (f x) := by
  have hF := hK.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans hK.isClosed.closure_eq.le)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    ((hF.image hf.continuous).isClosed.isOpen_compl.mem_nhds he)
  apply Metric.mem_nhds_iff.mpr
  refine ⟨δ / 2,half_pos hδ,?_⟩
  intro w hw
  by_contra hn
  let z := f x - w
  have hz : z ∈ ball 0 (δ / 2) := by
    rw [mem_ball,dist_zero_right,← dist_eq_norm,dist_comm]
    exact hw
  let g := fun y => f y + z
  have hg : Continuous g := hf.continuous.add continuous_const
  have hw' : f x ∉ g '' K := by
    rintro ⟨y,hy,h⟩
    exact hn ⟨y,hy,by
      dsimp [g,z] at h
      exact add_right_cancel (h.trans (by abel : f x = w + (f x - w)))⟩
  obtain ⟨ε,hε,hg'⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hK.image hg).isClosed.isOpen_compl.mem_nhds hw')
  let t := min ε (δ / 2)
  have ht : 0 < t := lt_min hε (half_pos hδ)
  let ψ : ContDiffBump (f x) := ⟨t / 2,t,half_pos ht,half_lt_self ht⟩
  have h₁ : mass K f ψ z = 0 := mass_vanish ψ fun y hy h =>
    hg' (closedBall_subset_closedBall (min_le_left _ _) h) ⟨y,hy,rfl⟩
  have h₂ (u : V) (hu : u ∈ ball 0 (δ / 2)) (y : V) (hy : y ∈ frontier K) :
      f y + u ∉ tsupport ψ := by
    rw [ψ.tsupport_eq]
    intro h
    apply hball (show f y ∈ ball (f x) δ from ?_) ⟨y,hy,rfl⟩
    have hp : dist (f y + u) (f x) ≤ δ / 2 :=
      (mem_closedBall.mp h).trans (min_le_right _ _)
    have hq := dist_triangle (f y) (f y + u) (f x)
    rw [dist_comm (f y) (f y + u),dist_self_add_left] at hq
    rw [mem_ball,dist_zero_right] at hu
    rw [mem_ball]
    linarith
  exact (positive_mass hK hx hf hd hs ψ).ne'
    ((mass_constant hK hf hc ψ.contDiff ψ.hasCompactSupport h₂ hz).trans h₁)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Degree
