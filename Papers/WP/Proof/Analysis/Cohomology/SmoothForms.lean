import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Genuine smooth differential forms on a real normed vector space, using
Mathlib's continuous alternating maps and its exterior derivative. This file
constructs additive cohomology; it does not assert a wedge product or a global
manifold de Rham ring. The real vector space `E = ℂ` gives the actual chart model
used by the projective-line geometry. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.SmoothForms
open ContinuousAlternatingMap
open scoped ContDiff
variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth `F`-valued differential `n`-forms on the actual vector space `E`. -/
def smoothForms (n : ℕ) : Submodule ℝ (E → E [⋀^Fin n]→L[ℝ] F) where
  carrier := {w | ContDiff ℝ ∞ w}
  zero_mem' := by change ContDiff ℝ ∞ (fun _ => (0 : E [⋀^Fin n]→L[ℝ] F)); exact contDiff_const
  add_mem' {w η} hw hη := by
    change ContDiff ℝ ∞ w at hw
    change ContDiff ℝ ∞ η at hη
    exact hw.add hη
  smul_mem' r w hw := by
    change ContDiff ℝ ∞ w at hw
    exact hw.const_smul r

instance smoothForms_addCommGroup (n : ℕ) : AddCommGroup (smoothForms E F n) :=
  (smoothForms E F n).addCommGroup

theorem smooth {n : ℕ} (w : smoothForms E F n) : ContDiff ℝ ∞ w.val := w.property

theorem contDiff_extDeriv {n : ℕ} (w : smoothForms E F n) :
    ContDiff ℝ ∞ (extDeriv w.val) := by
  exact (alternatizeUncurryFinCLM ℝ E F).contDiff (n := ∞) |>.comp
    ((smooth E F w).fderiv_right (by simp))

/-- The genuine exterior derivative, bundled as a linear map on smooth forms. -/
def differential (n : ℕ) : smoothForms E F n →ₗ[ℝ] smoothForms E F (n + 1) where
  toFun w := ⟨extDeriv w.val, contDiff_extDeriv E F w⟩
  map_add' w η := by
    apply Subtype.ext
    funext x
    exact extDeriv_add ((smooth E F w).differentiable (by simp)).differentiableAt
      ((smooth E F η).differentiable (by simp)).differentiableAt
  map_smul' r w := by
    apply Subtype.ext
    funext x
    exact extDeriv_smul r w.val

@[simp] theorem differential_apply {n : ℕ} (w : smoothForms E F n) :
    (differential E F n w).val = extDeriv w.val := rfl

theorem differential_squared (n : ℕ) (w : smoothForms E F n) :
    differential E F (n + 1) (differential E F n w) = 0 := by
  apply Subtype.ext
  exact extDeriv_extDeriv (smooth E F w) (by simp)

/-- Actual closed smooth forms. -/
def closedForms (n : ℕ) : Submodule ℝ (smoothForms E F n) :=
  (differential E F n).ker

instance closedForms_addCommGroup (n : ℕ) : AddCommGroup (closedForms E F n) :=
  (closedForms E F n).addCommGroup

/-- Actual exact forms of positive degree, viewed inside closed forms. -/
def exactForms (n : ℕ) : Submodule ℝ (closedForms E F (n + 1)) :=
  (differential E F n).range.comap (closedForms E F (n + 1)).subtype

theorem range_le_closedForms (n : ℕ) :
    (differential E F n).range ≤ closedForms E F (n + 1) := by
  rintro w ⟨η, rfl⟩
  exact differential_squared E F n η

/-- Additive positive-degree de Rham cohomology of the actual vector space. -/
abbrev CohomologySucc (n : ℕ) := closedForms E F (n + 1) ⧸ exactForms E F n

def classMap (n : ℕ) : closedForms E F (n + 1) →ₗ[ℝ] CohomologySucc E F n :=
  (exactForms E F n).mkQ

theorem classMap_eq_iff (n : ℕ) (w η : closedForms E F (n + 1)) :
    classMap E F n w = classMap E F n η ↔
      ∃ α : smoothForms E F n, differential E F n α = w.val - η.val :=
  Submodule.Quotient.eq _

theorem classMap_eq_zero_iff (n : ℕ) (w : closedForms E F (n + 1)) :
    classMap E F n w = 0 ↔
      ∃ α : smoothForms E F n, differential E F n α = w.val :=
  Submodule.Quotient.mk_eq_zero _

/-- The closed form represented by an actual exterior derivative. -/
def exactRepresentative (n : ℕ) (w : smoothForms E F n) : closedForms E F (n + 1) :=
  ⟨differential E F n w, differential_squared E F n w⟩

@[simp] theorem classMap_exactRepresentative (n : ℕ) (w : smoothForms E F n) :
    classMap E F n (exactRepresentative E F n w) = 0 :=
  (classMap_eq_zero_iff E F n _).mpr ⟨w, rfl⟩

end WP.Geometry.SmoothForms
