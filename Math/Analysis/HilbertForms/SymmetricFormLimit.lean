module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.InnerProductSpace.Continuous

/-! A Hilbert-space limit of genuine vectors of vanishing nonnegative
quadratic energy annihilates the represented symmetric operator. -/

public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter
open scoped Topology

namespace WP.Analysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem symmetric_form_real_schwarz (S : Submodule ℂ H) (B : S →ₗ[ℂ] H)
    (hSym : ∀ x y : S, inner ℂ (x : H) (B y) = inner ℂ (B x) (y : H))
    (hPos : ∀ x : S, 0 ≤ (inner ℂ (x : H) (B x)).re) (u v : S) :
    (inner ℂ (u : H) (B v)).re ^ 2 ≤
      (inner ℂ (u : H) (B u)).re * (inner ℂ (v : H) (B v)).re := by
  let a := (inner ℂ (u : H) (B u)).re
  let b := (inner ℂ (u : H) (B v)).re
  let c := (inner ℂ (v : H) (B v)).re
  have hSwap : (inner ℂ (v : H) (B u)).re = b := calc
    _ = (inner ℂ (B u) (v : H)).re := inner_re_symm (𝕜 := ℂ) _ _
    _ = b := congrArg Complex.re (hSym u v).symm
  have hQuadratic (t : ℝ) : 0 ≤ c * (t * t) + (2 * b) * t + a := by
    have hp := hPos (u + (t : ℂ) • v)
    change 0 ≤ (inner ℂ ((u : H) + (t : ℂ) • (v : H))
      (B (u + (t : ℂ) • v))).re at hp
    rw [map_add,map_smul] at hp
    simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,hSwap] at hp
    change 0 ≤ a + t * b + t * (b + t * c) at hp
    nlinarith only [hp]
  have hDiscrim := discrim_le_zero hQuadratic
  unfold discrim at hDiscrim
  change b ^ 2 ≤ a * c
  nlinarith only [hDiscrim]

/-- The ambient limit pairs to zero with the image of every vector in the
literal operator domain. -/
theorem inner_eq_zero_of_symmetric_form_limit (S : Submodule ℂ H) (B : S →ₗ[ℂ] H)
    (hSym : ∀ x y : S, inner ℂ (x : H) (B y) = inner ℂ (B x) (y : H))
    (hPos : ∀ x : S, 0 ≤ (inner ℂ (x : H) (B x)).re)
    (g : ℕ → S) (u : H)
    (hMass : Tendsto (fun n => (g n : H)) atTop (𝓝 u))
    (hEnergy : Tendsto (fun n => (inner ℂ (g n : H) (B (g n))).re) atTop (𝓝 0)) :
    ∀ v : S, inner ℂ u (B v) = 0 := by
  have hReal (v : S) : (inner ℂ u (B v)).re = 0 := by
    have hPair : Tendsto (fun n => (inner ℂ (g n : H) (B v)).re) atTop
        (𝓝 ((inner ℂ u (B v)).re)) :=
      Complex.continuous_re.continuousAt.tendsto.comp (hMass.inner tendsto_const_nhds)
    have hBound := tendsto_le_of_eventuallyLE (hPair.pow 2)
      (hEnergy.mul_const ((inner ℂ (v : H) (B v)).re))
      (Eventually.of_forall fun n => symmetric_form_real_schwarz S B hSym hPos (g n) v)
    rw [zero_mul] at hBound
    nlinarith only [hBound,sq_nonneg ((inner ℂ u (B v)).re)]
  intro v
  have hIm := hReal (Complex.I • v)
  rw [map_smul,inner_smul_right] at hIm
  simp only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,neg_eq_zero] at hIm
  apply Complex.ext
  · simpa only [Complex.zero_re] using hReal v
  · simpa only [Complex.zero_im] using hIm

end WP.Analysis
