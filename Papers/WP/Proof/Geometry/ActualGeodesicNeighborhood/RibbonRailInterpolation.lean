import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

/-! A local change from a vertex-sector rail to a central edge rail may be
made in the original common planar chart. Matching the zero walk and the
strict transverse orientation makes every convex interpolation invertible
near the original edge, by the actual inverse function theorem. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Function Set

namespace WP.V5.Stage1.GeodesicNeighborhood

private theorem railDerivative_bijective (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (hLong : L (1,0) = (1,0)) (hTrans : 0 < (L (0,1)).2) : Bijective L := by
  let b := (L (0,1)).1
  let c := (L (0,1)).2
  have hCoord (p : ℝ × ℝ) : L p = (p.1 + p.2 * b, p.2 * c) := by
    have hP : p = p.1 • ((1,0) : ℝ × ℝ) + p.2 • ((0,1) : ℝ × ℝ) := by
      apply Prod.ext <;> simp [smul_eq_mul]
    calc L p = L (p.1 • ((1,0) : ℝ × ℝ) + p.2 • ((0,1) : ℝ × ℝ)) := congrArg L hP
      _ = (p.1 + p.2 * b,p.2 * c) := by
        rw [map_add,map_smul,map_smul,hLong]
        apply Prod.ext <;> simp [b,c,smul_eq_mul]
  constructor
  · intro p q h
    rw [hCoord,hCoord] at h
    have h₂ := mul_right_cancel₀ hTrans.ne' (congrArg Prod.snd h)
    have h₁ := congrArg Prod.fst h
    change p.1 + p.2 * b = q.1 + q.2 * b at h₁
    rw [h₂] at h₁
    exact Prod.ext (add_right_cancel h₁) h₂
  · intro q
    refine ⟨(q.1 - (q.2 / c) * b,q.2 / c),?_⟩
    rw [hCoord]
    exact Prod.ext (sub_add_cancel q.1 _) (div_mul_cancel₀ q.2 hTrans.ne')

/-- In overlapping original edge coordinates the interpolated rail has the
same center point and is a local homeomorphism wherever both source rails
have positive transverse derivative and the original tangent speed. -/
theorem exists_ribbon_rail_blend_homeomorph
    (f g : ℝ × ℝ → ℝ × ℝ) (a : ℝ → ℝ) (s a' : ℝ)
    (L M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (hf : HasStrictFDerivAt f L (s,0)) (hg : HasStrictFDerivAt g M (s,0))
    (ha : HasStrictDerivAt a a' s) (he : g (s,0) = f (s,0))
    (hL : L (1,0) = (1,0)) (hM : M (1,0) = (1,0))
    (hLpos : 0 < (L (0,1)).2) (hMpos : 0 < (M (0,1)).2)
    (h₀ : 0 ≤ a s) (h₁ : a s ≤ 1) :
    ∃ E : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (s,0) ∈ E.source ∧ ∀ p, E p = f p + a p.1 • (g p - f p) := by
  let P : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hD : HasStrictFDerivAt (fun p : ℝ × ℝ => a p.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ a').comp P) (s,0) := by
    exact ha.hasStrictFDerivAt.comp (s,0) P.hasStrictFDerivAt
  let H : ℝ × ℝ → ℝ × ℝ := f + (fun p : ℝ × ℝ => a p.1) • (g - f)
  let T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := L + a s • (M - L)
  have hT : HasStrictFDerivAt H T (s,0) := by
    have hh := hf.add (hD.smul (hg.sub hf))
    have hD₀ : (g - f) (s,0) = 0 := sub_eq_zero.mpr he
    rw [hD₀,ContinuousLinearMap.smulRight_zero,add_zero] at hh
    exact hh
  have hLong : T (1,0) = (1,0) := by
    simp [T,hL,hM]
  have hTrans : 0 < (T (0,1)).2 := by
    have hMix : (T (0,1)).2 = (1 - a s) * (L (0,1)).2 + a s * (M (0,1)).2 := by
      change (L (0,1)).2 + a s * ((M (0,1)).2 - (L (0,1)).2) = _
      ring
    rw [hMix]
    rcases eq_or_lt_of_le h₀ with h | h
    · simpa only [←h,sub_zero,one_mul,zero_mul,add_zero] using hLpos
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h₁) hLpos.le) (mul_pos h hMpos)
  have hB := railDerivative_bijective T hLong hTrans
  let e := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hB.1)
    (LinearMap.range_eq_top.mpr hB.2)
  have he' : HasStrictFDerivAt H (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (s,0) := hT
  exact ⟨he'.toOpenPartialHomeomorph H,he'.mem_toOpenPartialHomeomorph_source,
    fun _ => rfl⟩

end WP.V5.Stage1.GeodesicNeighborhood
