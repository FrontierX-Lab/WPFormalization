import Papers.WP.Proof.V5.ShortCurves.Proofs.FS3.Numerator

/-! Exact coefficient tilt identity and strong FS3 prefactor. All coefficient
control comes from proved positive-convolution and coefficient estimates. -/

noncomputable section
namespace WP.V5.Stage1.ShortFS3
open Set Task2.ShortCurves

lemma primitive_volume_tilt_identity (P : PsiTheory) (g n : ℕ)
    (hg : 2 ≤ g) (hn : 2 ≤ n) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) xCritical) :
    RandomGeometry.primitiveSeparatingVolumeSum P g n =
      ((n : ℝ)/((2*Real.pi^2)*x)) *
        ((RandomGeometry.primitiveSeparatingSeries P g (x : ℂ)).re / markedF P g 1 x) *
        (tiltedCoefficientMass (RandomGeometry.primitiveSeparatingSeries P g) n x /
          tiltedCoefficientMass (iteratedDeriv 1 (Phi P g)) (n-1) x) := by
  rw [RandomGeometry.primitive_separating_series_volume_identity P g n hg,
    ShortTight.tight_coefficient_derivative_identity P g hg
      (RandomGeometry.primitiveSeparatingSeries P g) x hx
      (primitive_series_real_pos P g hg x ⟨hx.1.le,hx.2⟩) n (by omega)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma primitive_volume_strong_prefactor (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, ∀ g : ℕ, G ≤ g → ∀ n : ℕ, 2 ≤ n →
      RandomGeometry.primitiveSeparatingVolumeSum P g n ≤ C*sourcePrefactor g n := by
  obtain ⟨C,hC,hnum⟩ := primitive_series_point_mass_bound P
  obtain ⟨d,hd,Gd,hden⟩ := marked_saddle_denominator_lower_all_indices P
  obtain ⟨K,hK,Gs,hsep⟩ := ShortPositiveGenus.primitive_series_relative_bound P
  refine ⟨C*K/((2*Real.pi^2)*d),by positivity,Gd+Gs+10,?_⟩
  intro g hg n hn
  let x := RandomGeometry.primitiveSaddleX g n
  let Y := inverseY x
  let σ := Real.sqrt ((complexity g 1 : ℝ)*euler Psi x)
  have hg2 : 2 ≤ g := by omega
  have hs := source_saddle_spec g n hg2 hn
  have hx : x ∈ Ioo (0 : ℝ) xCritical := hs.1
  have hY : Y ∈ Ico (0 : ℝ) y₀ := (inverseY_branch x ⟨hx.1.le,hx.2⟩).1
  have hxy : XR Y = x := (inverseY_branch x ⟨hx.1.le,hx.2⟩).2
  have hh : 0 < (complexity g 1 : ℝ) := by
    exact_mod_cast (show 0 < complexity g 1 by unfold complexity; omega)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hh
    (mul_pos hx.1 (Analysis.Psi_deriv_pos_interior x ⟨hx.1.le,hx.2⟩)))
  have hF : 0 < markedF P g 1 x := markedF_positive_cusp_weight P g 1 (by omega)
    (by unfold Stable; omega) x ⟨hx.1.le,hx.2⟩
  have hS := primitive_series_real_pos P g hg2 x ⟨hx.1.le,hx.2⟩
  have hd' := hden g (by omega) (n-1) (by omega) x hx hs.2.symm
  change d ≤ σ*tiltedCoefficientMass (iteratedDeriv 1 (Phi P g)) (n-1) x at hd'
  have hmass : 0 < tiltedCoefficientMass (iteratedDeriv 1 (Phi P g)) (n-1) x :=
    pos_of_mul_pos_right (hd.trans_le hd') hσ.le
  have hratio : tiltedCoefficientMass (RandomGeometry.primitiveSeparatingSeries P g) n x /
      tiltedCoefficientMass (iteratedDeriv 1 (Phi P g)) (n-1) x ≤ C/d := by
    apply (div_le_iff₀ hmass).mpr
    have hn' : tiltedCoefficientMass (RandomGeometry.primitiveSeparatingSeries P g) n x ≤ C/σ :=
      hnum g (by omega) x hx n
    apply hn'.trans
    have hden' : d/σ ≤ tiltedCoefficientMass (iteratedDeriv 1 (Phi P g)) (n-1) x :=
      (div_le_iff₀ hσ).mpr (by nlinarith only [hd'])
    have hm := mul_le_mul_of_nonneg_left hden' (show 0 ≤ C/d by positivity)
    convert hm using 1
    field_simp
  have hsep' : (RandomGeometry.primitiveSeparatingSeries P g (x : ℂ)).re /
      markedF P g 1 x ≤ K*a Y*r Y^2/(g : ℝ)^2 := by
    simpa only [hxy] using hsep g (by omega) Y hY
  have hleft : 0 ≤ (n : ℝ)/((2*Real.pi^2)*x) :=
    div_nonneg (Nat.cast_nonneg _) (mul_pos (by positivity) hx.1).le
  have hp : 0 ≤ ((n : ℝ)/((2*Real.pi^2)*x)) *
      ((RandomGeometry.primitiveSeparatingSeries P g (x : ℂ)).re / markedF P g 1 x) :=
    mul_nonneg hleft (div_pos hS hF).le
  rw [primitive_volume_tilt_identity P g n hg2 hn x hx]
  calc
    _ ≤ ((n : ℝ)/((2*Real.pi^2)*x)) *
        ((RandomGeometry.primitiveSeparatingSeries P g (x : ℂ)).re / markedF P g 1 x) *
          (C/d) := mul_le_mul_of_nonneg_left hratio hp
    _ ≤ ((n : ℝ)/((2*Real.pi^2)*x)) * (K*a Y*r Y^2/(g : ℝ)^2) *
          (C/d) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsep' hleft) (by positivity)
    _ = _ := by dsimp [sourcePrefactor, x, Y]; field_simp

end WP.V5.Stage1.ShortFS3
