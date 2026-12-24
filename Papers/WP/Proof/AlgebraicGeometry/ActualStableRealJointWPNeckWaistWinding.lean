import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMultiContinue
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleCharacter

/-! Local tests for logarithms along a transverse waist orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)

def ZeroWinding (f : ℝ → ℂ) : Prop :=
  ∃ (G : ℝ → ℂ) (k : ℕ), Continuous G ∧ 0 < k ∧ (∀ a, Complex.exp (G a) = f a) ∧
    Periodic G (k : ℝ)

theorem zeroWinding_iff {f : ℝ → ℂ} {k : ℕ} (hk : 0 < k) (hp : Periodic f (k : ℝ)) :
    ZeroWinding f ↔ UnitWinding (fun a => f a * wave a) := by
  constructor
  · rintro ⟨G,l,hg,hl,h,hG⟩
    refine ⟨fun a => G a + a * Ω,l,hg.add (by fun_prop),by exact_mod_cast hl,?_,?_⟩
    · intro a
      simp only [Complex.exp_add,h,wave]
    intro a
    simp only [hG a,Complex.ofReal_add,add_mul,add_assoc]
  rintro ⟨G,l,hg,hl,h,hG⟩
  have h₀ : 0 < (k : ℝ) := by exact_mod_cast hk
  have hw : Periodic (fun a => f a * wave a) (k : ℝ) :=
    fun a => by simp only [hp a,wave_period k a]
  have hd := (unitWinding_iff hg h h₀ hw).mp ⟨G,l,hg,hl,h,hG⟩
  refine ⟨fun a => G a - a * Ω,k,hg.sub (by fun_prop),hk,?_,?_⟩
  · intro a
    rw [Complex.exp_sub,h,← wave,mul_div_cancel_right₀ _ (wave_ne a)]
  intro a
  simp only [true_increment hg h hw hd a,Complex.ofReal_add,add_mul,add_sub_add_right_eq_sub]

theorem zeroWinding_mul {f g R : ℝ → ℂ} {k : ℕ} (hk : 0 < k)
    (h : ZeroWinding f) (hr : Continuous R) (hp : Periodic R (k : ℝ))
    (he : ∀ a, g a = Complex.exp (R a) * f a) : ZeroWinding g := by
  obtain ⟨G,l,hg,hl,hf,hG⟩ := h
  refine ⟨R + G,k*l,hr.add hg,Nat.mul_pos hk hl,fun a => ?_,?_⟩
  · rw [he,Pi.add_apply,Complex.exp_add,hf]
  have h₁ : Periodic R ((k*l : ℕ) : ℝ) := by simpa [mul_comm] using hp.nat_mul l
  have h₂ : Periodic G ((k*l : ℕ) : ℝ) := by simpa using hG.nat_mul k
  intro a
  rw [Pi.add_apply,h₁,h₂,Pi.add_apply]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
