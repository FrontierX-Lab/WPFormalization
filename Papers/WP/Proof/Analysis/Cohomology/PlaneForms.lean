import Papers.WP.Proof.Analysis.Cohomology.SmoothForms
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! The actual real two-dimensional chart model: all alternating tensors above
degree two vanish. Consequently every smooth complex-plane 2-form is closed. -/
noncomputable section
namespace WP.Geometry.SmoothForms
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem plane_high_form_zero {n : ℕ} (hn : 2 < n)
    (a : ℂ [⋀^Fin n]→L[ℝ] F) : a = 0 := by
  ext v
  apply a.toAlternatingMap.map_linearDependent v
  intro hv
  have hh := hv.fintype_card_le_finrank
  simp only [Fintype.card_fin, Complex.finrank_real_complex] at hh
  exact (Nat.not_le.mpr hn) hh

theorem plane_two_form_closed (w : smoothForms ℂ F 2) :
    differential ℂ F 2 w = 0 := by
  apply Subtype.ext
  funext z
  exact plane_high_form_zero (by decide) _

/-- Any genuine smooth 2-form on this chart gives an actual closed representative. -/
def planeTwoClass (w : smoothForms ℂ F 2) : CohomologySucc ℂ F 1 :=
  classMap ℂ F 1 ⟨w, plane_two_form_closed w⟩

theorem planeTwoClass_eq_iff (w v : smoothForms ℂ F 2) :
    planeTwoClass w = planeTwoClass v ↔
      ∃ a : smoothForms ℂ F 1, differential ℂ F 1 a = w - v :=
  classMap_eq_iff ℂ F 1 _ _

end WP.Geometry.SmoothForms
