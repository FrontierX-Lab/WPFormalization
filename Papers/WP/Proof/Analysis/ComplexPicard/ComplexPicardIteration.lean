import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

noncomputable section
namespace WP.Analysis.ComplexPicard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- An actual normalized primitive of an entire vector-valued function. -/
def primitive (f : ℂ → E) (hf : Differentiable ℂ f) (z₀ : ℂ) (w₀ : E) : ℂ → E :=
  Classical.choose (hf.isExactOn_univ.with_val_at z₀ w₀)

theorem primitive_initial (f : ℂ → E) (hf : Differentiable ℂ f) (z₀ : ℂ) (w₀ : E) :
    primitive f hf z₀ w₀ z₀ = w₀ :=
  (Classical.choose_spec (hf.isExactOn_univ.with_val_at z₀ w₀)).1

theorem primitive_hasDerivAt (f : ℂ → E) (hf : Differentiable ℂ f)
    (z₀ : ℂ) (w₀ : E) (z : ℂ) : HasDerivAt (primitive f hf z₀ w₀) (f z) z :=
  (Classical.choose_spec (hf.isExactOn_univ.with_val_at z₀ w₀)).2 z (Set.mem_univ z)

def State (z₀ : ℂ) (w₀ : E) := {f : ℂ → E // Differentiable ℂ f ∧ f z₀ = w₀}

def step (F : ℂ × E → E) (hF : Differentiable ℂ F) (z₀ : ℂ) (w₀ : E)
    (f : State z₀ w₀) : State z₀ w₀ := by
  have hf : Differentiable ℂ (fun z => F (z, f.1 z)) :=
    hF.comp (differentiable_id.prodMk f.2.1)
  exact ⟨primitive _ hf z₀ w₀, fun z => (primitive_hasDerivAt _ hf z₀ w₀ z).differentiableAt,
    primitive_initial _ hf z₀ w₀⟩

theorem step_hasDerivAt (F : ℂ × E → E) (hF : Differentiable ℂ F) (z₀ : ℂ) (w₀ : E)
    (f : State z₀ w₀) (z : ℂ) : HasDerivAt (step F hF z₀ w₀ f).1 (F (z, f.1 z)) z :=
  primitive_hasDerivAt (fun z => F (z, f.1 z))
    (hF.comp (differentiable_id.prodMk f.2.1)) z₀ w₀ z

def iterate (F : ℂ × E → E) (hF : Differentiable ℂ F) (z₀ : ℂ) (w₀ : E) :
    ℕ → State z₀ w₀
  | 0 => ⟨fun _ => w₀, differentiable_const w₀, rfl⟩
  | n + 1 => step F hF z₀ w₀ (iterate F hF z₀ w₀ n)

/-- Actual entire Picard approximants, before restricting to a convergence disk. -/
def approximation (F : ℂ × E → E) (hF : Differentiable ℂ F) (z₀ : ℂ) (w₀ : E)
    (n : ℕ) : ℂ → E := (iterate F hF z₀ w₀ n).1

@[simp] theorem approximation_zero (F : ℂ × E → E) (hF : Differentiable ℂ F)
    (z₀ : ℂ) (w₀ : E) (z : ℂ) : approximation F hF z₀ w₀ 0 z = w₀ := rfl

theorem approximation_entire (F : ℂ × E → E) (hF : Differentiable ℂ F)
    (z₀ : ℂ) (w₀ : E) (n : ℕ) : Differentiable ℂ (approximation F hF z₀ w₀ n) :=
  (iterate F hF z₀ w₀ n).2.1

@[simp] theorem approximation_initial (F : ℂ × E → E) (hF : Differentiable ℂ F)
    (z₀ : ℂ) (w₀ : E) (n : ℕ) : approximation F hF z₀ w₀ n z₀ = w₀ :=
  (iterate F hF z₀ w₀ n).2.2

theorem approximation_succ_hasDerivAt (F : ℂ × E → E) (hF : Differentiable ℂ F)
    (z₀ : ℂ) (w₀ : E) (n : ℕ) (z : ℂ) :
    HasDerivAt (approximation F hF z₀ w₀ (n + 1)) (F (z, approximation F hF z₀ w₀ n z)) z :=
  step_hasDerivAt F hF z₀ w₀ (iterate F hF z₀ w₀ n) z

end WP.Analysis.ComplexPicard
