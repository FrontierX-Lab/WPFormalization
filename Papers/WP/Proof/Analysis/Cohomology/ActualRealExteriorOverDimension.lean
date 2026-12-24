import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Alternating real chart forms vanish in degrees above the actual real
dimension, by linear dependence of every tuple of test vectors. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.Cohomology

/-- A real continuous alternating form above the dimension of its model is zero. -/
theorem realAlternatingForm_eq_zero_of_finrank_lt {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E] {n : ℕ}
    (h : Module.finrank ℝ E < n) (ω : E [⋀^Fin n]→L[ℝ] ℝ) : ω = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  change ω.toAlternatingMap v = 0
  apply ω.toAlternatingMap.map_linearDependent v
  intro hv
  exact h.not_ge (by simpa only [Fintype.card_fin] using hv.fintype_card_le_finrank)

end WP.Geometry.Cohomology
