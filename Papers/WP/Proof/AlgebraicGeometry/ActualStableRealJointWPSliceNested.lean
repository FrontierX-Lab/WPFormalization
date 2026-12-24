import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceMovingClip
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspAnnulusPair

/-! The two moving cutoff scales separate the mixed Hessian factors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set MeasureTheory
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Slice
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a : E} {f w : E × ℂ → ℝ}
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville.Puncture

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem mask_pair {σ : E → ℂ} (ha : ContinuousAt σ a) (n : ℕ) (z : ℂ) :
    (mask σ n =ᶠ[𝓝 (a, z)] 0) ∨ (mask σ (3 * n + 2) =ᶠ[𝓝 (a, z)] 1) := by
  have ht : ContinuousAt (fun p : E × ℂ => p.2 - σ p.1) (a, z) :=
    continuousAt_snd.sub (ha.comp continuousAt_fst)
  rcases annulus_pair n (z - σ a) with h | h
  · exact Or.inl (ht.eventually h)
  exact Or.inr (ht.eventually h)

end Slice
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop
