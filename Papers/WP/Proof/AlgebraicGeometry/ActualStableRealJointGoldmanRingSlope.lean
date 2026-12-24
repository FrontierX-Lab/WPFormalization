import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRingChord

/-! Periodic integration by parts for the difference of two angular integrals. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology ContDiff
namespace WP.Analysis.PlanarRegularity.Annulus

local notation "U" => (Icc (0 : ℝ) 1)
local notation "S" => (ℝ × ℝ)
variable {a b r x : ℝ} {f g : S → ℝ}

def divided (f g : S → ℝ) (r : ℝ) (z : S) :=
  chord f r z * dt g z - dt f (r, z.2) * chord g r z

theorem divided_continuous (hf : onStrip a b f) (hg : onStrip a b g) (hr : r ∈ Icc a b) :
    ContinuousOn (divided f g r) (strip a b) := by
  have ht : ContinuousOn (fun z : S => dt f (r, z.2)) (strip a b) :=
    hf.angular.comp (continuousOn_const.prodMk continuousOn_snd) (fun _ hz => ⟨hr, hz.2⟩)
  exact ((chord_continuous hf hr).mul hg.angular).sub (ht.mul (chord_continuous hg hr))

theorem loop_difference (hf : onStrip a b f) (hg : onStrip a b g)
    (hp : ∀ u ∈ Icc a b, f (u, 1) = f (u, 0) ∧ g (u, 1) = g (u, 0) - 1)
    (hr : r ∈ Icc a b) (hx : x ∈ Icc a b) :
    (∫ t in (0 : ℝ)..1, divided f g r (x, t)) * (x - r) = loop f g x - loop f g r := by
  have hd (t : ℝ) (ht : t ∈ uIcc 0 1) : HasDerivAt
      (fun u => g (x, u) - g (r, u)) (dt g (x, t) - dt g (r, t)) t :=
    (hg.derivative hx t ht).sub (hg.derivative hr t ht)
  have h₁ := slice hf.cont hr
  have h₂ := slice hf.angular hr
  have h₃ := (slice hg.cont hx).sub (slice hg.cont hr)
  have h₄ := (slice hg.angular hx).sub (slice hg.angular hr)
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t => f (r, t)) (v := fun t => g (x, t) - g (r, t))
    (u' := fun t => dt f (r, t)) (v' := fun t => dt g (x, t) - dt g (r, t))
    (hf.derivative hr) hd h₂.intervalIntegrable h₄.intervalIntegrable
  rw [(hp r hr).1, (hp r hr).2, (hp x hx).2, sub_sub_sub_cancel_right,
    sub_self, zero_sub] at hi
  have he : (∫ t in (0 : ℝ)..1, divided f g r (x, t)) * (x - r) =
      (∫ t in (0 : ℝ)..1, (f (x, t) - f (r, t)) * dt g (x, t)) -
        ∫ t in (0 : ℝ)..1, dt f (r, t) * (g (x, t) - g (r, t)) := by
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub
      (f := fun t => (f (x, t) - f (r, t)) * dt g (x, t))
      (g := fun t => dt f (r, t) * (g (x, t) - g (r, t)))
      (((slice hf.cont hx).sub h₁).mul (slice hg.angular hx)).intervalIntegrable
      (h₂.mul h₃).intervalIntegrable]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hy : (x, t) ∈ strip a b := ⟨hx, ht⟩
    change divided f g r (x, t) * (x - r) = _
    rw [divided, sub_mul, mul_right_comm, mul_assoc (dt f _), chord_spec hf hr hy,
      chord_spec hg hr hy]
  rw [he, sub_eq_add_neg, ← hi, ← intervalIntegral.integral_add
    (f := fun t => (f (x, t) - f (r, t)) * dt g (x, t))
    (g := fun t => f (r, t) * (dt g (x, t) - dt g (r, t)))
    (((slice hf.cont hx).sub h₁).mul (slice hg.angular hx)).intervalIntegrable
    (h₁.mul h₄).intervalIntegrable, loop, loop, ← intervalIntegral.integral_sub
      (f := fun t => f (x, t) * dt g (x, t)) (g := fun t => f (r, t) * dt g (r, t))
      ((slice hf.cont hx).mul (slice hg.angular hx)).intervalIntegrable
      (h₁.mul (slice hg.angular hr)).intervalIntegrable]
  apply intervalIntegral.integral_congr
  intro t _
  ring

end WP.Analysis.PlanarRegularity.Annulus
