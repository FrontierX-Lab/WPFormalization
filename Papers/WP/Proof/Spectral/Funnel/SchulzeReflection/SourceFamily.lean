import Papers.WP.Proof.Spectral.Funnel.SchulzeReflection.Mirrors

/-! Genuine source-normalized generators, their exact relation, and their
physical Poincare translation length. No arbitrary assembly certificate is
inferred from discrete/free fields. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.SchulzeReflection
open WP.V5.Task2.CriticalMoving Set
open WP.Geometry.HyperbolicModel.Axial.Classification
open scoped MatrixGroups UpperHalfPlane Pointwise

def sourceGroup (s : ℝ) : Subgroup (GL (Fin 2) ℝ) :=
  Subgroup.closure {mirror3 * mirror2, mirror1 s * mirror3}

theorem normalized_group_eq_source (s : ℝ) :
    (normalizedGroup s).map Matrix.SpecialLinearGroup.toGL = sourceGroup s := by
  rw [normalizedGroup, MonoidHom.map_closure, Set.image_pair, sourceGroup,
    source_gamma1, source_gamma2]
  have h := Subgroup.closure_inv
    ({Matrix.SpecialLinearGroup.toGL (parabolicA 2),
      Matrix.SpecialLinearGroup.toGL (parabolicB (lowerParameter s))} : Set (GL (Fin 2) ℝ))
  simpa only [Set.inv_insert, Set.inv_singleton, map_inv] using h.symm

theorem actual_group_eq_source (s : ℝ) :
    ((twoParabolicSLGroup (rho s)).map (MulAut.conj (scaling s)).toMonoidHom).map
      Matrix.SpecialLinearGroup.toGL = sourceGroup s := by
  rw [actual_group_conjugate, normalized_group_eq_source]

theorem third_generator_trace (s : ℝ) :
    Matrix.trace (parabolicA 2 * parabolicB (lowerParameter s)).val =
      -(2 * Real.cosh (s / 2)) := by
  change Matrix.trace (!![1, 2; 0, 1] * !![1, 0; -lowerParameter s, 1]) = _
  norm_num [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hd := Real.cosh_two_mul (s / 4)
  have hi := Real.cosh_sq_sub_sinh_sq (s / 4)
  rw [show 2 * (s / 4) = s / 2 by ring] at hd
  unfold lowerParameter rho
  nlinarith

theorem third_generator_physical_length (s : ℝ) (hs : 0 < s) :
    hyperbolicTranslationLength (parabolicA 2 * parabolicB (lowerParameter s)) = s := by
  have hc : 1 < Real.cosh (s / 2) := Real.one_lt_cosh.mpr (by linarith)
  have ha : |Matrix.trace (parabolicA 2 * parabolicB (lowerParameter s)).val| =
      2 * Real.cosh (s / 2) := by
    rw [third_generator_trace, abs_neg, abs_of_pos (mul_pos (by norm_num) (Real.cosh_pos _))]
  change WP.Geometry.HyperbolicModel.Axial.translationLength _ = s
  rw [translationLength_eq_arcosh _ (by rw [ha]; linarith), ha]
  norm_num only [mul_div_cancel_left₀ (Real.cosh (s / 2)) (by norm_num : (2 : ℝ) ≠ 0)]
  rw [Real.arcosh_cosh (by linarith : 0 ≤ s / 2)]
  ring

theorem endpoint_third_trace :
    Matrix.trace (parabolicA 2 * parabolicB (lowerParameter 0)).val = -2 := by
  rw [third_generator_trace]
  norm_num

/-- The fixed coordinate vertices are 0,1,infinity. The moving finite circle
has exactly the two real endpoints0 and4/rho^2; at s=0 its second endpoint is1. -/
theorem circle_real_endpoints (s : ℝ) (x : ℝ) :
    (x - radius s) ^ 2 = radius s ^ 2 ↔ x = 0 ∨ x = 4 / rho s ^ 2 := by
  have he : 4 / rho s ^ 2 = 2 * radius s := by unfold radius; ring
  rw [he]
  constructor
  · intro h
    have hm : x * (x - 2 * radius s) = 0 := by nlinarith
    rcases mul_eq_zero.mp hm with hz | hz
    · exact Or.inl hz
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> ring

theorem endpoint_circle_right : 2 * radius 0 = 1 := by rw [radius_zero]; norm_num

theorem source_lengths_continuous :
    Continuous (fun s : ℝ => (![0, 0, s] : Fin 3 → ℝ)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> fun_prop

theorem source_lengths_compact (S : ℝ) :
    IsCompact ((fun s : ℝ => (![0, 0, s] : Fin 3 → ℝ)) '' Icc 0 S) :=
  isCompact_Icc.image source_lengths_continuous

end WP.V5.Spectral.SchulzeReflection
