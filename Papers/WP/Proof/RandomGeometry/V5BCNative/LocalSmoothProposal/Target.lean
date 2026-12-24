import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Topology.MetricSpace.Isometry

/-! UNINHABITED generic ordinary candidate. These are the actual Mathlib
Poincare upper-half-plane distance and real smooth manifold, no paper
objects, arbitrary metric, Source field or limiting conclusion. -/
noncomputable section
open scoped UpperHalfPlane Manifold ContDiff
namespace WP.V5.Brownian.BC.LocalSmoothProposal
open _root_.Classical in
def extendOpenIsometry (U V : Set ℍ) (e : U ≃ᵢ V) (z : ℍ) : ℍ :=
  if hz : z∈U then (e ⟨z,hz⟩).val else UpperHalfPlane.I

def LocalSmoothIsometryTarget : Prop :=
  ∀ (U V : Set ℍ),IsOpen U → IsOpen V → ∀ e : U ≃ᵢ V,
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (extendOpenIsometry U V e) U ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (extendOpenIsometry V U e.symm) V

end WP.V5.Brownian.BC.LocalSmoothProposal
