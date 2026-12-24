import Mathlib

/-!
The integer graph-exponent argument in v5 source
appN-positive-density-orbits.tex:159–215 (Appendix T).
This proves only the exact exponent identities and leading-count
classification. The actual summed graph-weight estimate, coefficient
ratios, boundary factors and root asymptotics are distinct internal
mathematical obligations, not structure fields supplied by this file.
-/

namespace WP.Spectral

/-- Exponent after the Gamma convolution and the single exact cusp-label
prefactor `n = O(g)`, for `c` distinguished carriers. -/
def positiveGraphExponent (c h k u w : ℕ) : ℤ :=
  2 * c + 1 - 2 * h - k + u - w

/-- The Gamma index difference plus the single `n` prefactor gives exactly
the paper's exponent, before imposing connectedness. -/
theorem positive_graph_exponent_from_stable_complexity
    (g c h k u w : ℕ) :
    ((2 * (g : ℤ) - 2 * h - k + 2 * c - 2 + u) - w + 1) -
        (2 * g - 1) + 1 = positiveGraphExponent c h k u w := by
  unfold positiveGraphExponent
  ring

/-- Connectedness bounds the exponent by the value used to identify
leading graphs. Arithmetic is in integers, with no truncated subtraction. -/
theorem positive_graph_exponent_connected_bound
    (c h k u v w σ : ℕ)
    (hconnected : (u : ℤ) + v + w + c - 1 + σ ≤ k) :
    positiveGraphExponent c h k u w ≤
      (c : ℤ) + 2 - 2 * h - v - 2 * w - σ := by
  unfold positiveGraphExponent
  omega

/-- Once there is a stable exterior vertex, the graph has order at most
the number of distinguished carriers. This does not assert an analytic
weight bound for any actual geometric graph. -/
theorem positive_graph_exponent_le_roots
    (c h k u v w σ : ℕ)
    (hconnected : (u : ℤ) + v + w + c - 1 + σ ≤ k)
    (hw : 1 ≤ w) : positiveGraphExponent c h k u w ≤ c := by
  have hb := positive_graph_exponent_connected_bound c h k u v w σ hconnected
  omega

/-- Exact equality of the exponent forces precisely the source's planar
carrier, one stable exterior vertex, no degree-two cap and no seam counts.
The remaining topological tree/root description must be proved for the
actual gluing graph, rather than encoded as a new axiom here. -/
theorem positive_graph_exponent_eq_roots_iff
    (c h k u v w σ : ℕ)
    (hconnected : (u : ℤ) + v + w + c - 1 + σ ≤ k)
    (hw : 1 ≤ w) :
    positiveGraphExponent c h k u w = c ↔
      h = 0 ∧ v = 0 ∧ w = 1 ∧ σ = 0 ∧ k = u + c := by
  unfold positiveGraphExponent
  omega

/-- Every nonleading integer count configuration loses at least one power
of genus. Applying this to graph weights still requires the original
summed-weight theorem and its uniform constants. -/
theorem positive_graph_exponent_nonleading
    (c h k u v w σ : ℕ)
    (hconnected : (u : ℤ) + v + w + c - 1 + σ ≤ k)
    (hw : 1 ≤ w)
    (hnot : ¬ (h = 0 ∧ v = 0 ∧ w = 1 ∧ σ = 0 ∧ k = u + c)) :
    positiveGraphExponent c h k u w ≤ (c : ℤ) - 1 := by
  have hle := positive_graph_exponent_le_roots c h k u v w σ hconnected hw
  have hne := (positive_graph_exponent_eq_roots_iff c h k u v w σ hconnected hw).not.mpr hnot
  omega

end WP.Spectral
