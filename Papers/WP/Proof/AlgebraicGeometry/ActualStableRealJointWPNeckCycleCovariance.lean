import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleParameter
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The continuous correction under time shifts of the original reading. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)


theorem family_correction {Z : Type} [TopologicalSpace Z] (f : Z → ℝ → ℂ)
    (P : Z → ℕ → Prop) (hf : Continuous (uncurry f)) (h : ∀ z, ∃ c : ℕ, 0 < c ∧ P z c ∧
      (∀ᶠ y in 𝓝 z, Periodic (f y) c) ∧
      ∃ H : ℝ → ℂ, Continuous H ∧ (∀ a, Complex.exp (H a) = f z a) ∧
        ∀ a, H (a + (c : ℝ)) = H a + ((c : ℝ) : ℂ) * Ω) :
    ∃ (H : Z → ℝ → ℂ) (B : Z → ℝ), Continuous B ∧
      (∀ z, Continuous (H z) ∧ ∀ a, Complex.exp (H z a) = f z a) ∧
      (∀ z, ∃ c : ℕ, 0 < c ∧ P z c ∧ B z = correction (H z) c ∧
        ∀ a, H z (a + (c : ℝ)) = H z a + ((c : ℝ) : ℂ) * Ω) ∧
      ∀ z z' t, (∀ a, f z' a = f z (a+t)) →
        B z' = B z + t - (H z t - H z 0).im / (2 * Real.pi) := by
  choose c hc₀ hP hl H hH he hp using h
  have hc (z) : 0 < (c z : ℝ) := by exact_mod_cast hc₀ z
  have he' : Continuous (fun p : Z × ℝ => Complex.exp (H p.1 p.2)) := by
    simp_rw [he]
    exact hf
  have hl' (z : Z) : ∃ k : ℝ, 0 < k ∧ ∀ᶠ y in 𝓝 z, Periodic (Complex.exp ∘ H y) k := by
    exact ⟨c z,hc z,(hl z).mono fun y hy a => by simp only [Function.comp_def,he,hy a]⟩
  refine ⟨H, fun z => correction (H z) (c z),
    continuous_correction_choice H hH he' (fun z => c z) hc hp hl',fun z => ⟨hH z,he z⟩,
    fun z => ⟨c z,hc₀ z,hP z,rfl,hp z⟩,?_⟩
  intro z z' t ht
  rw [← correction_shift (hH z) (hc z) (hp z) t]
  refine correction_congr (hH z') ((hH z).comp (continuous_id.add continuous_const))
    (hc z') (hc z) (hp z') ?_ ?_
  · intro a
    rw [add_right_comm,hp]
  intro a
  rw [he,he,ht]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
