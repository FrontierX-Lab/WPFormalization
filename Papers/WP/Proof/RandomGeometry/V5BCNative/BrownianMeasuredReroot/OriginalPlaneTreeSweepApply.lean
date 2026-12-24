import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSweepCompatible

/-! The exceptional event is expressed in the original labels and limiting
graph distance. Only the possibility of a return to one of the two sides is
required. The argument works even if a geodesic has multiple lifts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter Set
open scoped unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
open WP.V5.Brownian.TangentCoding Mark Sweep

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure Boltzmann.Triple}

def Meets (w : Boltzmann.Triple) (n : ℕ) (a : ℝ) (x : ℕ → I) (i : ℕ) : Prop :=
  ∃ k : ℕ, i < k ∧ k < n ∧ ∃ (r : ℝ) (y : I), 0 ≤ r ∧ r ≤ a ∧
    w.2 (x (k + 1), y) ≤ r ∧ w.2 (y, x (k + 2)) ≤ a - r ∧
    Down w (x (i + 1)) y (((k - i : ℕ) : ℝ) * a + r)

def missed (n i : ℕ) : Set Observed :=
  {ω | ∃ (x : ℕ → I) (a : ℝ), 0 < a ∧ x 0 = 0 ∧ x (n + 1) = ω.2 ∧
    ((n : ℝ) + 1) * a = ω.1.2 ((0 : I), ω.2) ∧
    (∀ j ≤ n, ω.1.2 (x j, x (j + 1)) ≤ a) ∧
    ¬Meets ω.1 n a x i ∧ ¬Meets ω.1 n a (Geometry.back n x) (n - 1 - i)}

def exceptions (ω : Observed) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun i => ω ∈ missed n i)

theorem ae_sweep_bound (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    ∀ᵐ w ∂μ.toMeasure, ∀ (t : I) (n : ℕ) (a r : ℝ),
      ((n : ℝ) + 1) * a = w.2 ((0 : I), t) → 0 < a → 0 ≤ r →
      (∀ x y : I, w.2 (x, y) ≤ a → dist (proj w x) (proj w y) ≤ r) →
      dist (proj w (0 : I)) (proj w t) ≤ w.2 ((0 : I), t) +
        (((exceptions (w, t) n).card : ℝ) + 1) * 3 * r := by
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
  intro t n a r he ha hr hmod
  obtain ⟨x, a', hx, ht, _, he', hs⟩ := hm 0 t n
  obtain rfl : a' = a := mul_left_cancel₀ (by positivity) (he'.trans he.symm)
  have hsteps : g.Steps n a' x := by
    unfold Geometry.Steps
    rw [hd]
    exact fun i hi => (hs i hi).le
  have hg : g.Reaches n a' 0 t (exceptions (w, t) n) := by
    intro p i hi hb
    obtain ⟨p, hp⟩ := p
    have hst := hp.2.2
    unfold Geometry.Steps at hst
    rw [hd] at hst
    by_cases h : Meets w n a' p i
    · exact Or.inl (contact _ _ _ _ h)
    right
    apply contact
    by_contra h'
    exact hb (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,
      ⟨p, a', ha, hp.1, hp.2.1, he, hst, h, h'⟩⟩)
  have htri (x y z : I) : g.D x z ≤ g.D x y + g.D y z := by
    rw [hD]
    exact dist_triangle _ _ _
  have hzero (x : I) : g.D x x = 0 := by simp [hD]
  have hm' : ∀ x y, g.d x y ≤ a' → g.D x y ≤ r := by
    rw [hd, hD]
    exact hmod
  have h := g.sum_bound ha ⟨x, hx, ht, hsteps⟩ hg htri hzero hr hm'
  rw [hD, he] at h
  exact h

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
