import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleDescent

/-! The determinant of a chart change cancels in the ratio of two hyperbolic densities. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Relative
namespace Hyperbolic

variable {ι : Type} [Fintype ι] {J : E →L[ℝ] E} {x : E}
    {K : Relative.Cover ι J x} {A B : Curvature K} {φ ψ : ι → E × ℂ → ℝ}
    {i j : ι} {z : ℂ}

theorem density_change (h : Hyperbolic A φ) (hz : z ∈ (K.change i j).coord.source) :
    Real.exp (φ i (x, z)) = |(fderiv ℝ (K.change i j).coord z).det| *
      Real.exp (φ j (x, (K.change i j).coord z)) := by
  have hi : locus K i z := Or.inr ⟨j, Or.inl hz⟩
  have hj : locus K j ((K.change i j).coord z) :=
    Or.inr ⟨i, Or.inr ((K.change i j).coord.map_source hz)⟩
  have he := first_change A hz
  rw [h.vertical_eq hi, h.vertical_eq hj, ← mul_div_assoc] at he
  exact (div_left_inj' Real.pi_ne_zero).mp he

theorem log_ratio (h : Hyperbolic A φ) (h' : Hyperbolic B ψ)
    (hz : z ∈ (K.change i j).coord.source) :
    φ i (x, z) - ψ i (x, z) =
      φ j (x, (K.change i j).coord z) - ψ j (x, (K.change i j).coord z) := by
  apply Real.exp_injective
  rw [Real.exp_sub, Real.exp_sub, div_eq_div_iff (Real.exp_ne_zero _) (Real.exp_ne_zero _),
    h.density_change hz, h'.density_change hz]
  ring

end Hyperbolic
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
