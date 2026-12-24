import Papers.WP.Proof.Spectral.OperatorFormCore.RealSpectrumReciprocal
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! The spectral infimum of the original nonnegative partial operator is attained
in its real spectrum, and is an eigenvalue below the essential spectrum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set InnerProductSpace

namespace WP.V5.Spectral.OperatorFormCore

open WP.V5.Task2.CriticalMoving.PartialSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H]

/-- The literal real spectrum of a closed nonnegative self-adjoint partial operator
has a least point. -/
theorem nonnegative_realSpectrum_isLeast
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hClosed : A.IsClosed)
    (hNonnegative : ∀ u : A.domain, 0 ≤ (inner ℂ (u : H) (A u)).re) :
    IsLeast (realSpectrum A) (sInf (realSpectrum A)) := by
  obtain ⟨R,hRight,hLeft,hR,_⟩ := nonnegative_selfAdjoint_graph_shiftedInverse A hA hClosed hNonnegative
  have hRpos : R.IsPositive := (ContinuousLinearMap.isPositive_def').mpr ⟨hR,fun y => by
    obtain ⟨hy,he⟩ := hRight y
    change 0 ≤ (inner ℂ (R y) y).re
    have hSelf : (inner ℂ (R y) (R y)).re = ‖R y‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) (R y)
    calc
      0 ≤ (inner ℂ (R y) (A ⟨R y,hy⟩ + R y)).re := by
        rw [inner_add_right, Complex.add_re, hSelf]
        exact add_nonneg (hNonnegative ⟨R y,hy⟩) (sq_nonneg _)
      _ = _ := by rw [he]⟩
  have hRnorm : 0 < ‖R‖ := by
    apply norm_pos_iff.mpr
    intro hZero
    obtain ⟨y,hy⟩ := exists_ne (0 : H)
    obtain ⟨hyR,he⟩ := hRight y
    have hz : R y = 0 := by rw [hZero]; rfl
    have hu : (⟨R y,hyR⟩ : A.domain) = 0 := Subtype.ext hz
    rw [hu, LinearPMap.map_zero, hz, add_zero] at he
    exact hy he.symm
  have hSpec : (‖R‖ : ℝ) ∈ spectrum ℝ R :=
    CStarAlgebra.norm_mem_spectrum_of_nonneg R
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr hRpos)
  let m := ‖R‖⁻¹ - 1
  have hm' : m + 1 = ‖R‖⁻¹ := sub_add_cancel _ _
  have hm : m + 1 ≠ 0 := hm'.trans_ne (inv_ne_zero hRnorm.ne')
  have hLeast : IsLeast (realSpectrum A) m := by
    refine ⟨(mem_realSpectrum_iff_reciprocal_mem A R hR hRight hLeft m hm).mpr
      (by simpa only [hm',inv_inv] using hSpec),?_⟩
    intro t ht
    have ht₀ : 0 ≤ t := nonnegative_selfAdjoint_realSpectrum_subset A hA hClosed hNonnegative ht
    have hPlus : 0 < t + 1 := by linarith only [ht₀]
    have hts := (mem_realSpectrum_iff_reciprocal_mem A R hR hRight hLeft t hPlus.ne').mp ht
    have hBound : (t + 1)⁻¹ ≤ ‖R‖ := by
      simpa only [Real.norm_of_nonneg (inv_nonneg.mpr hPlus.le)] using
        spectrum.norm_le_norm_of_mem hts
    have hh := (inv_le_inv₀ hRnorm (inv_pos.mpr hPlus)).2 hBound
    rw [inv_inv] at hh
    dsimp only [m]
    linarith
  simpa only [hLeast.csInf_eq] using hLeast

/-- A lower bound for the essential spectrum implies an attained bottom
when the spectral infimum is strictly smaller. -/
theorem nonnegative_bottom_isEigenvalue_of_essential_subset
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hClosed : A.IsClosed)
    (hNonnegative : ∀ u : A.domain, 0 ≤ (inner ℂ (u : H) (A u)).re)
    {q : ℝ} (hEssential : essentialRealSpectrum A ⊆ Ici q)
    (hBottom : sInf (realSpectrum A) < q) : IsEigenvalue A (sInf (realSpectrum A)) := by
  have hOutside : sInf (realSpectrum A) ∉ essentialRealSpectrum A :=
    fun h => (not_le_of_gt hBottom) (hEssential h)
  exact ((mem_realSpectrum_iff_isIsolatedFiniteMultiplicityEigenvalue A hOutside).1
    (nonnegative_realSpectrum_isLeast A hA hClosed hNonnegative).1).1

end WP.V5.Spectral.OperatorFormCore
