import Mathlib

/-! Canonical metric-measure relaxation, with the paper's energy normalization.
This is a generic definition proposal, not a definition by an arbitrary energy
field. No equality with smooth Sobolev energy or surface Laplacian is assumed.
The finite-energy subtype is not yet asserted to be a Hilbert/vector space. -/
noncomputable section
namespace WP.Analysis.MetricRelaxation
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
universe u
variable {Q : Type u} [MetricSpace Q] [MeasurableSpace Q]

/-- Upper local metric slope, with the empty punctured supremum equal to zero.
On a smooth Riemannian manifold this is the pointwise limsup slope, not the
larger asymptotic Lipschitz constant obtained by varying both endpoints. -/
def localSlope (f : Q → ℝ) (x : Q) : ℝ≥0∞ :=
  ⨅ r : {r : ℝ // 0 < r},
    ⨆ y : {y : Q // y ≠ x ∧ dist y x < r.val},
      ENNReal.ofReal (|f y.val - f x| / dist y.val x)

/-- Genuine compactly supported Lipschitz functions in L2(mu).
MemLp is normal membership data, not an asserted energy or spectral conclusion. -/
def CompactLipschitzL2 (μ : Measure Q) :=
  {f : Q → ℝ // HasCompactSupport f ∧
    (∃ K : ℝ≥0, LipschitzWith K f) ∧ MemLp f 2 μ}

/-- The actual a.e.-class in the real L2 space. -/
def CompactLipschitzL2.toL2 {μ : Measure Q} (f : CompactLipschitzL2 μ) : Lp ℝ 2 μ :=
  f.property.2.2.toLp f.val

/-- Integral of the squared metric slope. There is no factor 1/2. -/
def compactLipschitzEnergy (μ : Measure Q) (f : CompactLipschitzL2 μ) : ℝ≥0∞ :=
  ∫⁻ x, localSlope f.val x ^ 2 ∂μ

/-- Infimum of liminf energies over all actual L2-convergent compactly supported
Lipschitz sequences. An unavailable approximating sequence contributes top.
The value is on the L2 a.e.-class u itself, not an arbitrary representative. -/
def relaxedDirichletEnergy (μ : Measure Q) (u : Lp ℝ 2 μ) : ℝ≥0∞ :=
  ⨅ f : ℕ → CompactLipschitzL2 μ,
    ⨅ _ : Tendsto (fun n => (f n).toL2) atTop (𝓝 u),
      Filter.liminf (fun n => compactLipschitzEnergy μ (f n)) atTop

/-- Finite relaxed energy; no vector-space or gradient identification is asserted. -/
def H1Domain (μ : Measure Q) : Set (Lp ℝ 2 μ) :=
  {u | relaxedDirichletEnergy μ u < ⊤}

/-- Real L2 mass squared, embedded in the nonnegative extended reals. -/
def l2Mass (μ : Measure Q) (u : Lp ℝ 2 μ) : ℝ≥0∞ := ENNReal.ofReal (‖u‖ ^ 2)

/-- Extended Rayleigh quotient. Applications exclude u=0 explicitly. -/
def rayleighQuotient (μ : Measure Q) (u : Lp ℝ 2 μ) : ℝ≥0∞ :=
  relaxedDirichletEnergy μ u / l2Mass μ u

/-- Rayleigh infimum on a specified actual L2 subset, excluding zero and requiring
finite energy. S may later be a proven full-tail cusp-zero subspace or a
mean-zero subspace; no such identification is included in this definition. -/
def rayleighInfimum (μ : Measure Q) (S : Set (Lp ℝ 2 μ)) : ℝ≥0∞ :=
  ⨅ u : {u : Lp ℝ 2 μ // u ∈ S ∧ u ∈ H1Domain μ ∧ u ≠ 0},
    rayleighQuotient μ u.val

end WP.Analysis.MetricRelaxation
