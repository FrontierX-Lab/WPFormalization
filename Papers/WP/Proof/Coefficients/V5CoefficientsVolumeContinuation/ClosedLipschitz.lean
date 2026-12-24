import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.ClosedInsertion
import Papers.WP.Proof.Analysis.StationaryComplexExtension
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.Continuation
open Set Filter WP.Analysis
open scoped Topology

lemma norm_derivWithin_le_of_closed_lipschitz (f : ℝ→ℝ) (a b C : ℝ) (hab : a<b)
    (hC : 0≤C) (h : ∀ x∈Icc a b,∀ y∈Icc a b,|f y-f x|≤C*|y-x|)
    (x : ℝ) (hx : x∈Icc a b) : |derivWithin f (Icc a b) x|≤C := by
  by_cases hd : DifferentiableWithinAt ℝ f (Icc a b) x
  · have hacc := (uniqueDiffWithinAt_iff_accPt).mp (uniqueDiffOn_Icc hab x hx)
    have : NeBot (𝓝[Icc a b \ {x}] x) := by
      rw [←accPt_principal_iff_nhdsWithin]
      exact hacc
    have ht := (hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt).norm
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hne : y≠x := by simpa only [mem_singleton_iff] using hy.2
    rw [slope_def_field,Real.norm_eq_abs,abs_div]
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr (h x hx y hy.1)
  · rw [derivWithin_zero_of_not_differentiableWithinAt hd,abs_zero]
    exact hC

lemma closed_stationary_lipschitz (x y : ℝ) (hx : x∈Icc (0:ℝ) y₀)
    (hy : y∈Icc (0:ℝ) y₀) : |T y-T x|≤|y-x| := by
  obtain ⟨Ω,hΩ,hcover,F,hF,hmatch⟩ := stationary_common_complex_extension
  let f : ℝ→ℝ := fun Y => (F (Y:ℂ)).re
  let f' : ℝ→ℝ := fun Y => (deriv F (Y:ℂ)).re
  have hd (Y : ℝ) (hY : Y∈Icc (0:ℝ) y₀) : HasDerivWithinAt f (f' Y) (Icc 0 y₀) Y :=
    (hF _ (hcover Y hY)).differentiableAt.hasDerivAt.real_of_complex.hasDerivWithinAt
  have hb (Y : ℝ) (hY : Y∈Icc (0:ℝ) y₀) : ‖f' Y‖≤1 := by
    by_cases he : Y=y₀
    · subst Y
      dsimp only [f']
      rw [stationary_extension_deriv_critical Ω F hF hcover hmatch]
      norm_num
    · have hi : Y∈Ico (0:ℝ) y₀ := ⟨hY.1,lt_of_le_of_ne hY.2 he⟩
      dsimp only [f']
      rw [stationary_extension_deriv_interior Ω F hF hcover hmatch Y hi,Complex.ofReal_re,Real.norm_eq_abs]
      exact abs_le.mpr ⟨T_deriv_lower_interior Y hi,(T_deriv_neg_interior Y hi).le.trans (by norm_num)⟩
  have hh := (convex_Icc (0:ℝ) y₀).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hx hy
  simpa only [f,hmatch x hx,hmatch y hy,Complex.ofReal_re,Real.norm_eq_abs,one_mul] using hh

end WP.V5.CoefficientsVolume.Continuation
