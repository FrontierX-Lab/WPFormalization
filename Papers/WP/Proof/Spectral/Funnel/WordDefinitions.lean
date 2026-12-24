import Mathlib
import Papers.WP.Proof.Geometry.HyperbolicAxis

/-! Pure actual A/B and literal-word definitions, relocated without changing
any public full name, complete kernel type or function value. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving
open Set MeasureTheory Filter Real
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

def parabolicA (w : ℝ) : SL(2, ℝ) :=
  ⟨!![1, w; 0, 1], by simp [Matrix.det_fin_two]⟩

def parabolicB (w : ℝ) : SL(2, ℝ) :=
  ⟨!![1, 0; -w, 1], by simp [Matrix.det_fin_two]⟩

/-- Actual Poincare translation length of an SL(2,R) isometry. -/
abbrev hyperbolicTranslationLength := WP.Geometry.HyperbolicModel.Axial.translationLength

/-- The ordered cyclic alternating word from the source, with integral powers. -/
def alternatingWord (s : ℝ) {q : ℕ} (m n : Fin q → ℤ) : SL(2, ℝ) :=
  (List.ofFn fun i : Fin q =>
    parabolicA (2 * cosh (s / 4)) ^ m i *
      parabolicB (2 * cosh (s / 4)) ^ n i).prod

end WP.V5.Task2.CriticalMoving
