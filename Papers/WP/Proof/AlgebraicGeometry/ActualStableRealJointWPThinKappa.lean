import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinRecover

/-! Cancel all normalizations of the recovered bracket. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External Cutting WP.V5.GenuineChildCut

theorem bracket_kappa {g n : ℕ} (d : Fin n → ℕ) (h : Stable g n)
    (hd : ∑ i, d i ≤ dimension g n)
    (hb : geometricBracket (cohomologyData g n) d = WP.mixedBracket P g (List.ofFn d)) :
    geometricKappaSum g (List.ofFn d) = kappaPsiSum P g (List.ofFn d) := by
  have hm := mixed_transform P g (List.ofFn d)
    (by simpa only [List.length_ofFn] using h)
    (by simpa only [List.sum_ofFn,List.length_ofFn] using hd)
  have hd₀ : (4 : ℝ) ^ (List.ofFn d).sum * (2 * Real.pi ^ 2) ^ WP.deficit g (List.ofFn d)
      ≠ 0 := by positivity
  have he := (div_eq_iff hd₀).mp hm
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_apply,List.sum_ofFn] at he
  rw [coeff_scale,coeff_kappa d h hd,he] at hb
  have ho : (∏ i, (WP.oddFactorial (d i) : ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact_mod_cast oddFactorial_ne_zero _
  apply mul_left_cancel₀ (mul_ne_zero ho hd₀)
  rw [List.sum_ofFn,kappaPsiSum]
  convert hb using 1 <;> ring

theorem sample_face {g : ℕ} (d : List ℕ) (hn : 0 < d.length)
    (hs : Stable g d.length) (hd : d.sum ≤ dimension g d.length)
    (he : ∀ T : Fin d.length → ℝ, (∀ i, 0 < T i) →
      (actualWPModuliMeasure g d.length (face d.get T) Set.univ).toReal =
        boundaryValue g d.length (face d.get T)) :
    geometricKappaSum g d = kappaPsiSum P g d := by
  have hb := bracket_face P g d hn hs hd he
  have hc := bracket_kappa P d.get hs (by simpa using hd) (by simpa using hb)
  simpa using hc

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
