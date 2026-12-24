import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLocalSum

import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLocalMissed

/-! Localized comparison on a prescribed range of endpoint distances. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter Set
open scoped unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
open WP.V5.Brownian.TangentCoding Mark Sweep

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure Boltzmann.Triple}

theorem ae_interior_bound (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    ∀ᵐ w ∂μ.toMeasure, ∀ (t : I) (A : ℝ) (k j : ℕ) (a r R : ℝ),
      let n := (2 : ℕ) ^ j
      let m := (2 : ℕ) ^ (j - k)
      m + m ≤ n + 1 → A⁻¹ ≤ w.2 ((0 : I), t) → w.2 ((0 : I), t) ≤ A →
      ((n : ℝ) + 1) * a = w.2 ((0 : I), t) → 0 < a → 0 ≤ r →
      (∀ x y : I, w.2 (x, y) ≤ a → dist (proj w x) (proj w y) ≤ r) →
      (∀ x y : I, w.2 (x, y) ≤ (m : ℝ) * a → dist (proj w x) (proj w y) ≤ R) →
      dist (proj w (0 : I)) (proj w t) ≤ w.2 ((0 : I), t) +
        (((localExceptions (w, t) A k j).card : ℝ) + 1) * 3 * r + 2 * R := by
  classical
  filter_upwards [ae_compatible hφ hμ, ae_certified_step hφ hμ, ae_geodesic_mesh hφ hμ]
    with w h hc hm
  obtain ⟨g, hd, hD, hz⟩ := h
  have contact (n : ℕ) (a : ℝ) (x : ℕ → I) (i : ℕ) (h : Meets w n a x i) :
      g.Contact n a x i := by
    obtain ⟨k, hi, hk, b, y, hb, hb', hx, hy, u, v, hu, hv, he, hcost⟩ := h
    obtain ⟨h₁, h₂⟩ := hc _ _ _ _ _ hu hv he hcost
    unfold Geometry.Contact
    rw [hd, hD, hz]
    exact ⟨k, hi, hk, b, y, hb, hb', hx, hy, h₁, h₂⟩
  intro t A k j a r R n m hsize h₀ h₁ he ha hr hmod hcap
  obtain ⟨x, a', hx, ht, _, he', hs⟩ := hm 0 t n
  obtain rfl : a' = a := mul_left_cancel₀ (by positivity) (he'.trans he.symm)
  have hsteps : g.Steps n a' x := by
    unfold Geometry.Steps
    rw [hd]
    exact fun i hi => (hs i hi).le
  have hg : g.InteriorReaches n m a' 0 t (localExceptions (w, t) A k j) := by
    intro p i hi hi' hb
    obtain ⟨p, hp⟩ := p
    have hst := hp.2.2
    unfold Geometry.Steps at hst
    rw [hd] at hst
    by_cases h : Meets w n a' p i
    · exact Or.inl (contact _ _ _ _ h)
    right
    apply contact
    by_contra h'
    have hin : i < n := (Nat.le_add_right _ _).trans_lt hi'
    exact hb (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin, h₀, h₁, hi, hi',
      ⟨p, a', ha, hp.1, hp.2.1, he, hst, h, h'⟩⟩)
  have htri (x y z : I) : g.D x z ≤ g.D x y + g.D y z := by
    rw [hD]
    exact dist_triangle _ _ _
  have hzero (x : I) : g.D x x = 0 := by simp [hD]
  have hm' : ∀ x y, g.d x y ≤ a' → g.D x y ≤ r := by
    rw [hd, hD]
    exact hmod
  have hcap' : ∀ x y, g.d x y ≤ (m : ℝ) * a' → g.D x y ≤ R := by
    rw [hd, hD]
    exact hcap
  have h := g.interior_sum ha ⟨x, hx, ht, hsteps⟩ hg (by unfold m; positivity)
    hsize htri hzero hr hm' hcap'
  rw [hD, he] at h
  exact h

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
