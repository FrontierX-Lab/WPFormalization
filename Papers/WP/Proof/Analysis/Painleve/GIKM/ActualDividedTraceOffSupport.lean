import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedOffSupport

/-! Physical contour avoidance from the explicit side inequalities. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Metric Set

theorem mem_actualDividedOffSupport_of_conditions {a ρ : ℝ} {z : ℂ}
    (hs : z ∉ range (saddleContour a)) (hi : z.im ≠ 0)
    (hu : Real.sqrt 3 * (z.re + 2 * a) + z.im ≠ 0)
    (hl : Real.sqrt 3 * (z.re + 2 * a) - z.im ≠ 0)
    (hr : ‖z + 2 * (a : ℂ)‖ ≠ a * ρ) : z ∈ actualDividedOffSupport a ρ := by
  have hS : z ∉ sphere (-2 * (a : ℂ)) (a * ρ) := by
    rw [mem_sphere, dist_eq_norm, show z - (-2 * (a : ℂ)) = z + 2 * (a : ℂ) by ring]
    exact hr
  change ¬ ((((z ∈ range (saddleContour a) ∨ z.im = 0) ∨
    Real.sqrt 3 * (z.re + 2 * a) + z.im = 0) ∨ Real.sqrt 3 * (z.re + 2 * a) - z.im = 0) ∨
    z ∈ sphere (-2 * (a : ℂ)) (a * ρ))
  exact fun hz => hz.elim (fun h => h.elim (fun h => h.elim (fun h => h.elim hs hi) hu) hl) hS

end WP.Analysis.PainleveKapaevSaddleActual
