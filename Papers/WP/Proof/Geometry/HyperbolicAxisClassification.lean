import Papers.WP.Proof.Geometry.HyperbolicPrimitiveAxis
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints

noncomputable section

open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.Geometry.HyperbolicModel.Axial.AxisClassification

open Uniqueness Classification

/-- The actual horizontal unipotent in SL₂(ℝ). -/
def unipotent (s : ℝ) : SL(2, ℝ) :=
  ⟨!![1, s; 0, 1], by simp [Matrix.det_fin_two]⟩

theorem unipotent_smul (s : ℝ) (z : ℍ) : unipotent s • z = s +ᵥ z := by
  rw [UpperHalfPlane.ext_iff, UpperHalfPlane.coe_vadd,
    UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [unipotent, add_comm]

/-- Horizontal translations have arbitrarily small displacement high in ℍ. -/
theorem unipotent_displacement_le (s : ℝ) (z : ℍ) :
    dist z (unipotent s • z) ≤ |s| / z.im := by
  rw [unipotent_smul]
  have h := UpperHalfPlane.dist_le_dist_coe_div_sqrt z (s +ᵥ z)
  simpa [UpperHalfPlane.coe_vadd, UpperHalfPlane.vadd_im,
    Real.sqrt_mul_self z.im_pos.le, dist_eq_norm, sub_add_eq_sub_sub,
    Complex.norm_real, Real.norm_eq_abs] using h

theorem exists_small_unipotent_displacement (s ε : ℝ) (hε : 0 < ε) :
    ∃ z : ℍ, dist z (unipotent s • z) < ε := by
  let y := |s| / ε + 1
  have hy : 0 < y := by dsimp [y]; positivity
  let z : ℍ := ⟨⟨0, y⟩, hy⟩
  refine ⟨z, (unipotent_displacement_le s z).trans_lt ?_⟩
  change |s| / y < ε
  rw [div_lt_iff₀ hy]
  dsimp [y]
  nlinarith only [div_mul_cancel₀ |s| hε.ne', hε]

/-- A trace-two matrix is explicitly SL-conjugate to a horizontal unipotent.
This includes the identity, and assumes no spectral decomposition. -/
theorem normal_form_trace_two (A : SL(2, ℝ)) (hA : Matrix.trace A.val = 2) :
    ∃ P : SL(2, ℝ), ∃ s : ℝ, A = P * unipotent s * P⁻¹ := by
  have ht : A 0 0 + A 1 1 = 2 := by simpa [Matrix.trace_fin_two] using hA
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  by_cases hc : A 1 0 = 0
  · rw [hc, mul_zero, sub_zero] at hd
    have ha : A 0 0 = 1 := by
      nlinarith only [hd, ht, sq_nonneg (A 0 0 - 1),
        congrArg (fun x : ℝ => x * A 0 0) ht]
    have hdd : A 1 1 = 1 := by linarith only [ht, ha]
    refine ⟨1, A 0 1, ?_⟩
    simp only [one_mul, inv_one, mul_one]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unipotent, ha, hc, hdd]
  · let P : SL(2, ℝ) := ⟨!![A 0 0 - 1, -1 / A 1 0; A 1 0, 0], by
      simp [Matrix.det_fin_two, hc]⟩
    have hAP : A * P = P * unipotent (-1 / A 1 0) := by
      apply Subtype.ext
      change A.val * P.val = P.val * (unipotent (-1 / A 1 0)).val
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, P, unipotent]
      · nlinarith only [hd, congrArg (fun x : ℝ => x * A 0 0) ht]
      · field_simp [hc]
        ring
      · nlinarith only [congrArg (fun x : ℝ => x * A 1 0) ht]
    refine ⟨P, -1 / A 1 0, ?_⟩
    calc
      A = A * P * P⁻¹ := by group
      _ = P * unipotent (-1 / A 1 0) * P⁻¹ := by rw [hAP]

theorem exists_small_displacement_of_trace_two (A : SL(2, ℝ))
    (hA : Matrix.trace A.val = 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ z : ℍ, dist z (A • z) < ε := by
  obtain ⟨P, s, rfl⟩ := normal_form_trace_two A hA
  obtain ⟨z, hz⟩ := exists_small_unipotent_displacement s ε hε
  refine ⟨P • z, ?_⟩
  simpa [conjugate_displacement] using hz

/-- Every elliptic SL matrix has an actual upper-half-plane fixed point. -/
theorem exists_fixedPoint_of_abs_trace_lt_two (A : SL(2, ℝ))
    (hA : |Matrix.trace A.val| < 2) : ∃ z : ℍ, A • z = z := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  have hgval : g.val = A.val := by simp [g]
  have hdet : g.val.det = 1 := hgval ▸ A.property
  have hell : g.IsElliptic := by
    change g.val.discr < 0
    rw [Matrix.discr_fin_two, hgval, A.property]
    have hh := abs_lt.mp hA
    nlinarith [sq_nonneg (Matrix.trace A.val)]
  refine ⟨UpperHalfPlane.fixedPt g hell, ?_⟩
  exact (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (by rw [hdet]; norm_num) hell).mpr rfl

/-- A positive-period real isometric axis forces its actual SL representative
to be hyperbolic. The elliptic and both parabolic trace boundaries are ruled out. -/
theorem hyperbolic_of_positive_axis (A : SL(2, ℝ)) (a : ℝ → ℍ) (ha : Isometry a)
    (P : ℝ) (hP : 0 < P) (htrans : ∀ t, A • a t = a (t + P)) :
    2 < |Matrix.trace A.val| := by
  by_contra h
  have hle := le_of_not_gt h
  rcases lt_or_eq_of_le hle with hlt | heq
  · obtain ⟨z, hz⟩ := exists_fixedPoint_of_abs_trace_lt_two A hlt
    have hp := period_le_displacement A a ha P hP htrans z
    rw [hz, dist_self] at hp
    exact (not_le_of_gt hP) hp
  · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp heq with hp | hn
    · obtain ⟨z, hz⟩ := exists_small_displacement_of_trace_two A hp P hP
      exact (not_lt_of_ge (period_le_displacement A a ha P hP htrans z)) hz
    · have hneg : Matrix.trace (-A).val = 2 := by simpa using congrArg Neg.neg hn
      obtain ⟨z, hz⟩ := exists_small_displacement_of_trace_two (-A) hneg P hP
      rw [neg_smul] at hz
      exact (not_lt_of_ge (period_le_displacement A a ha P hP htrans z)) hz

end WP.Geometry.HyperbolicModel.Axial.AxisClassification
