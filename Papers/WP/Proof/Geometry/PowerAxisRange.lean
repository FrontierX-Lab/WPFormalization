import Papers.WP.Proof.Geometry.OriginalSimplePositiveCollar

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel.Axial Classification PrimitiveRoots

/-- Nonzero integer powers have the same actual unoriented hyperbolic axis.
The sign of the power is handled by reversing the unit-speed line. -/
theorem range_hyperbolicAxis_eq_of_zpow (A B : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (hB : 2 < |Matrix.trace B.val|)
    (n : ℤ) (hc : A = B ^ n) :
    range (hyperbolicAxis A hA) = range (hyperbolicAxis B hB) := by
  have hn : n ≠ 0 := by
    intro hn
    have hA1 : A = 1 := by simpa only [hn, zpow_zero] using hc
    norm_num [hA1, Matrix.trace_fin_two] at hA
  let a := hyperbolicAxis A hA
  let b := hyperbolicAxis B hB
  let L := translationLength B
  have ha : Isometry a := isometry_hyperbolicAxis A hA
  have hb : Isometry b := isometry_hyperbolicAxis B hB
  have hL : 0 < L := translationLength_pos B hB
  have ht (t : ℝ) : A • b t = b (t + (n : ℝ) * L) := by
    rw [hc]
    exact zpow_smul_axis B b L (hyperbolicAxis_translates B hB) n t
  rcases lt_or_gt_of_ne hn with hn | hn
  · have hnR : (n : ℝ) < 0 := by exact_mod_cast hn
    have hb' : Isometry (fun t => b (-t)) :=
      hb.comp (Isometry.of_dist_eq (fun s t => by simp only [dist_neg_neg]))
    have ht' (t : ℝ) : A • b (-t) = b (-(t + (-(n : ℝ)) * L)) := by
      rw [ht]
      congr 1
      ring
    obtain ⟨r, hr⟩ := HyperbolicModel.FreeLoops.axes_eq_shift A
      (fun t => b (-t)) a hb' ha ((-(n : ℝ)) * L) (translationLength A)
      (mul_pos (neg_pos.mpr hnR) hL) (translationLength_pos A hA)
      ht' (hyperbolicAxis_translates A hA)
    have heq := range_eq_of_parameter_shift a (fun t => b (-t)) r hr
    change range a = range b
    rw [heq]
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨-t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨-t, by simp only [neg_neg]⟩
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨r, hr⟩ := HyperbolicModel.FreeLoops.axes_eq_shift A b a hb ha
      ((n : ℝ) * L) (translationLength A) (mul_pos hnR hL)
      (translationLength_pos A hA) ht (hyperbolicAxis_translates A hA)
    exact range_eq_of_parameter_shift a b r hr

/-- Conjugation transports the actual axis, with no choice of phase or
orientation added to the hypotheses. -/
theorem range_hyperbolicAxis_conjugate (A B : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|)
    (hC : 2 < |Matrix.trace (B * A * B⁻¹).val|) :
    range (hyperbolicAxis (B * A * B⁻¹) hC) =
      range (fun t => B • hyperbolicAxis A hA t) := by
  let g := fun t => B • hyperbolicAxis A hA t
  have hg : Isometry g := (isometry_smul ℍ B).comp (isometry_hyperbolicAxis A hA)
  have ht (t : ℝ) : (B * A * B⁻¹) • g t = g (t + translationLength A) := by
    dsimp only [g]
    simp only [mul_smul, inv_smul_smul]
    rw [hyperbolicAxis_translates]
  obtain ⟨r, hr⟩ := HyperbolicModel.FreeLoops.axes_eq_shift (B * A * B⁻¹)
    g (hyperbolicAxis (B * A * B⁻¹) hC) hg (isometry_hyperbolicAxis _ hC)
    (translationLength A) (translationLength (B * A * B⁻¹))
    (translationLength_pos A hA) (translationLength_pos _ hC)
    ht (hyperbolicAxis_translates _ hC)
  exact range_eq_of_parameter_shift _ _ r hr

end WP.Geometry.HyperbolicCollar
