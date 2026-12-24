import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspMixedBound

/-! Controlling the geodesic curvature by horizontal and transverse derivatives. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℂ → ℝ} {x : ℂ} {r : ℝ}

local notation "D" r:max => closedBall (0 : ℂ) r
local notation "S" r:max => sphere (0 : ℂ) r

variable {a : E} {s : ℝ} {u v : E × ℂ → ℝ}
local notation "K" => ball a s


open MeasureTheory Boundary
open scoped Real
open Plane

variable {w : ℂ → ℝ} {z : ℂ}


variable {p : E × ℂ}
local notation "Z₀" => (ver E 1, ver E Complex.I)

variable (J : E →L[ℝ] E)
local notation "m" x:max y:max => mixed x y (asComplex u)
local notation "b₀" b:max => basePair J b

theorem horizontal_bound [FiniteDimensional ℝ E] (hr : 0 < r) (hu : Regular a r r u)
    (hc : ∀ y ∈ ball a r, CompleteDisk r (fun z => u (y, z))) (b c : E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ D r, z ≠ 0 →
      ‖(m (b₀ b) (b₀ c)) (a, z)‖ ≤ M := by
  have hl (i j) := ((all_base_jets hr hu hc 1 j).base i).limited
  obtain ⟨A, ha, h₁⟩ := hl b c
  obtain ⟨B, hb, h₂⟩ := hl (J b) (J c)
  obtain ⟨C, hc', h₃⟩ := hl b (J c)
  obtain ⟨F, hf, h₄⟩ := hl (J b) c
  refine ⟨(A + B + (C + F)) / 4, by positivity, ?_⟩
  intro z hz hn
  have ht := hu _ (mem_closedBall_self hr.le) _ hz hn
  have hp : a ∈ ball a r := mem_ball_self hr
  refine (mixed_bound ht (hor b) (hor (J b)) (hor c) (hor (J c))).trans ?_
  exact div_le_div_of_nonneg_right (add_le_add
    (add_le_add (h₁ _ hp _ hz hn) (h₂ _ hp _ hz hn))
    (add_le_add (h₃ _ hp _ hz hn) (h₄ _ hp _ hz hn))) (by norm_num)

theorem residual_regular (h : ContDiffAt ℝ ∞ u p) (b c : E) :
    ContDiffAt ℝ ∞ (residual J u b c) p :=
  Complex.imCLM.contDiff.contDiffAt.comp p
    (geo_smooth (asComplex_smooth h) Z₀ (b₀ b) (b₀ c))

theorem residual_bound (h : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ u q) (b c : E) :
    ‖Real.exp (u p) * residual J u b c p‖ ≤
      Real.exp (u p) * ‖(m (b₀ b) (b₀ c)) p‖ +
      (‖(m Z₀ (b₀ b)) p‖ ^ 2 + ‖(m Z₀ (b₀ c)) p‖ ^ 2) := by
  have hs := mixed_cc (h.mono fun _ ht => asComplex_smooth ht)
    (Eventually.of_forall fun _ => Complex.conj_ofReal _) (b₀ b) Z₀
  have hm : ‖(m (b₀ b) Z₀) p‖ = ‖(m Z₀ (b₀ b)) p‖ := by
    rw [← hs, RCLike.norm_conj]
  have he : ‖area (asComplex u) p‖ = Real.exp (u p) := by
    simp [area, asComplex, Complex.norm_exp]
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (Real.exp_pos _).le).trans ?_
  rw [geo, Pi.add_apply, Pi.mul_apply]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le).trans ?_
  rw [mul_add, norm_mul, lift, Pi.div_apply, Pi.neg_apply, norm_div, norm_neg, hm, he]
  apply add_le_add le_rfl
  rw [← mul_assoc, mul_div_cancel₀ _ (Real.exp_pos _).ne']
  nlinarith [sq_nonneg (‖(m Z₀ (b₀ b)) p‖ - ‖(m Z₀ (b₀ c)) p‖)]

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
