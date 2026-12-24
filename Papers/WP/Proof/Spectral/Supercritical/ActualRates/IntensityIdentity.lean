import Papers.WP.Proof.Spectral.Targets.HeckeModelIntensity
import Papers.WP.Proof.RandomGeometry.QuadraticLengthIntensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The density and square-root pushforward descriptions of the original
`2t dt` limiting law have exactly the same measure on the closed half-line. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal NNReal

namespace WP.V5.Stage1.SupercriticalActualRates

open WP.RandomGeometry WP.V5.Task2.CriticalMoving.Next

/-- The literal density in the public §17 target is the quadratic length
intensity used by the actual point process law. -/
theorem supercriticalIntensity_eq_quadraticLengthIntensity :
    supercriticalIntensity = quadraticLengthIntensity := by
  symm
  apply Measure.ext_of_Icc' _ _
    (fun _ _ _ => isCompact_Icc.measure_lt_top.ne)
  intro a b hab
  have hSet : Icc a b = Ioc a b ∪ {a} := by
    ext x
    simp only [mem_Icc, mem_union, mem_Ioc, mem_singleton_iff]
    constructor
    · rintro ⟨hax, hxb⟩
      rcases hax.lt_or_eq with h | h
      · exact Or.inl ⟨h, hxb⟩
      · exact Or.inr h.symm
    · rintro (⟨hax, hxb⟩ | rfl)
      · exact ⟨hax.le, hxb⟩
      · exact ⟨le_rfl, hab⟩
  calc
    quadraticLengthIntensity (Icc a b) = quadraticLengthIntensity (Ioc a b) := by
      nth_rw 1 [hSet]
      refine le_antisymm ((measure_union_le _ _).trans_eq ?_)
        (measure_mono subset_union_left)
      rw [quadraticLengthIntensity_singleton, add_zero]
    _ = ENNReal.ofReal ((b : ℝ)^2 - (a : ℝ)^2) := quadraticLengthIntensity_Ioc a b
    _ = supercriticalIntensity (Icc a b) := by
      symm
      rw [supercriticalIntensity, withDensity_apply _ measurableSet_Icc]
      change (∫⁻ t in Icc a b, ENNReal.ofReal (2*(t:ℝ)) ∂(volume.comap (Subtype.val))) = _
      calc
        _ = ∫⁻ x in (Subtype.val : ℝ≥0 → ℝ) '' Icc a b, ENNReal.ofReal (2*x) :=
          setLIntegral_subtype (μ := (volume : Measure ℝ)) (s := Ici (0 : ℝ))
            measurableSet_Ici (Icc a b) (fun x => ENNReal.ofReal (2*x))
        _ = ENNReal.ofReal ((b : ℝ)^2 - (a : ℝ)^2) := by
          have hImage : (Subtype.val : ℝ≥0 → ℝ) '' Icc a b = Icc (a : ℝ) (b : ℝ) := by
            ext x
            constructor
            · rintro ⟨t, ⟨ht₁, ht₂⟩, rfl⟩
              exact ⟨ht₁, ht₂⟩
            · rintro ⟨hx₁, hx₂⟩
              exact ⟨⟨x, a.property.trans hx₁⟩, ⟨hx₁, hx₂⟩, rfl⟩
          rw [hImage]
          have hC : Continuous (fun x : ℝ => 2*x) := continuous_const.mul continuous_id
          have hI : IntegrableOn (fun x : ℝ => 2*x) (Icc (a : ℝ) (b : ℝ)) :=
            hC.integrableOn_Icc
          have hPos : 0 ≤ᵐ[volume.restrict (Icc (a : ℝ) (b : ℝ))] fun x => 2*x :=
            (ae_restrict_mem measurableSet_Icc).mono
              (fun x hx => mul_nonneg (by norm_num) (a.property.trans hx.1))
          rw [← ofReal_integral_eq_lintegral_ofReal hI hPos,
            integral_const_mul, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (show (a : ℝ) ≤ b from hab), integral_id]
          congr 1
          ring

end WP.V5.Stage1.SupercriticalActualRates
