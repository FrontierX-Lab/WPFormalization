import Papers.WP.Proof.V5.ShortCurves.Proofs.FS3.Denominator

/-! Positive-convolution point-mass control for the actual full separating
series. It is proved coefficient by coefficient from its original finite sum
of genuine cut products, with one bound uniform over every child genus. -/

noncomputable section
namespace WP.V5.Stage1.ShortFS3
open Set Task2.ShortCurves
open scoped BigOperators

lemma primitive_series_real_pos (P : PsiTheory) (g : ℕ) (hg : 2 ≤ g)
    (x : ℝ) (hx : x ∈ Ico (0 : ℝ) xCritical) :
    0 < (RandomGeometry.primitiveSeparatingSeries P g (x : ℂ)).re := by
  rw [ShortPositiveGenus.primitive_series_ofReal P g x hx]
  apply Finset.sum_pos
  · intro i hi
    have hs := (RandomGeometry.primitive_separating_genera_budget g i hg
      (Finset.mem_range.mp hi)).1
    have hs0 : Stable (i+1) 1 := by simpa [RandomGeometry.primitiveSeparatingGenera] using hs 0
    have hs1 : Stable (g-(i+1)) 1 := by simpa [RandomGeometry.primitiveSeparatingGenera] using hs 1
    exact mul_pos
      (markedF_positive_cusp_weight P (i+1) 1 (by omega) hs0 x hx)
      (markedF_positive_cusp_weight P (g-(i+1)) 1 (by omega) hs1 x hx)
  · exact ⟨0,Finset.mem_range.mpr (by omega)⟩

lemma primitive_series_point_mass_bound (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℕ, 10 ≤ g → ∀ x ∈ Ioo (0 : ℝ) xCritical,
      ∀ n : ℕ,
        tiltedCoefficientMass (RandomGeometry.primitiveSeparatingSeries P g) n x ≤
          C / Real.sqrt ((complexity g 1 : ℝ)*euler Psi x) := by
  obtain ⟨C,hC,hpoint⟩ := TightSeparating.cutProduct_point_mass_bound P
  refine ⟨C,hC,?_⟩
  intro g hg x hx n
  have hg2 : 2 ≤ g := by omega
  have hS := primitive_series_real_pos P g hg2 x ⟨hx.1.le,hx.2⟩
  unfold tiltedCoefficientMass
  apply (div_le_iff₀ hS).mpr
  rw [RandomGeometry.primitive_separating_series_coefficient,
    ShortPositiveGenus.primitive_series_ofReal P g x ⟨hx.1.le,hx.2⟩,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hb := RandomGeometry.primitive_separating_genera_budget g i hg2 hi'
  have hp : ∀ _i : Fin 2, 1 ≤ (1 : ℕ) := by intro j; omega
  have hp' := hpoint g hg 2 (RandomGeometry.primitiveSeparatingGenera g i)
    (fun _ => 1) hp hb.1 hb.2.1 (fun _ _ => 0) x hx n
  have hpos := TightSeparating.cutProductG_real_positive P
    (RandomGeometry.primitiveSeparatingGenera g i) (fun _ => 1) hp hb.1
    (fun _ _ => 0) x ⟨hx.1.le,hx.2⟩
  have hmul := (div_le_iff₀ hpos).mp hp'
  rw [← RandomGeometry.primitive_separating_term_cut_coefficient P g i hg2 hi' n,
    RandomGeometry.primitive_separating_cut_ofReal P g i hg2 hi' x ⟨hx.1.le,hx.2⟩]
    at hmul
  exact hmul

end WP.V5.Stage1.ShortFS3
