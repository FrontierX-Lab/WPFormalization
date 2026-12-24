import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualExteriorConeDirections
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualInteriorConeRecessiveColumn

/-! The exact original second columns in the two exterior jump formulas
are read in the recessive columns of their actual rotated cone solutions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix PainleveKapaevActual PainleveInfinityActual
open PainleveSpectralActual PainleveSpectralConeActual PainleveVerticalActual
open scoped Topology Matrix.Norms.Elementwise

private theorem norm_kapaevRotation_unit (j : ℤ) : ‖kapaevRotation j‖ = 1 := by
  simp [kapaevRotation,Complex.norm_exp,Complex.mul_re]

private theorem exterior_rotation_norm_infinity {a : ℝ} (ha : 0 < a) (j : ℤ)
    (ε : ℝ) : Tendsto (fun t : ℝ => ‖kapaevRotation j ^ 3 * (⟨-2*a-t,ε*t⟩ : ℂ)‖) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_id
  exact Eventually.of_forall fun t => by
    change t ≤ ‖kapaevRotation j ^ 3 * (⟨-2 * a - t, ε * t⟩ : ℂ)‖
    rw [norm_mul, norm_pow, norm_kapaevRotation_unit, one_pow, one_mul]
    have h := Complex.re_le_norm (-(⟨-2 * a - t, ε * t⟩ : ℂ))
    rw [Complex.neg_re, norm_neg] at h
    change -(-2 * a - t) ≤ ‖(⟨-2 * a - t, ε * t⟩ : ℂ)‖ at h
    linarith

private theorem upperExterior_eigenRotation_read :
    kapaevEigenvectorRotation 1 * exteriorLowerEntry = firstSpectralColumn := by
  rcases kapaevEigenvectorRotation_cases 1 with h|h
  · norm_num [kapaevPhaseSign_eq] at h
  · rw [h.2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sigma1,exteriorLowerEntry,firstSpectralColumn,Matrix.mul_apply,Fin.sum_univ_two]

private theorem lowerExterior_eigenRotation_read : kapaevEigenvectorRotation (-2) = 1 := by
  rcases kapaevEigenvectorRotation_cases (-2) with h|h
  · exact h.2
  · norm_num [kapaevPhaseSign_eq] at h

private theorem lowerExterior_select_projection : secondSpectralColumn * exteriorLowerEntry = exteriorLowerEntry := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [secondSpectralColumn,exteriorLowerEntry,Matrix.mul_apply,Fin.sum_univ_two]

/-- The original second column on the true upper exterior saddle ray comes
from the first recessive column in the exact rotated normalization. -/
theorem original_upper_exterior_recessive_column_exponential {a : ℝ} (ha : 0 < a)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) :
    ∃ C d : ℝ, 0 ≤ C ∧ 0 < d ∧ ∀ᶠ t : ℝ in atTop,
      ‖actualCyclicUpperFrame (-1) x (kapaevPhysicalUpperRay a t) * exteriorLowerEntry‖ ≤
        C * ‖kapaevPhysicalUpperRay a t‖ *
          Real.exp (-d * (Real.sqrt ‖kapaevPhysicalUpperRay a t‖) ^ 5) := by
  let x₁ := kapaevRotation 1*x
  have hx₁ : x₁ ∈ actualKapaevRegularSet (-1) := actualKapaevRegularSet_inverse_rotation hx (-1)
  let Z (t : ℝ) := kapaevRotation 1 ^ 3 * kapaevPhysicalUpperRay a t
  have hNorm : Tendsto (fun t : ℝ => ‖Z t‖) atTop atTop := exterior_rotation_norm_infinity ha 1 (Real.sqrt 3)
  have hSign : (conePhase 0 (4*Real.pi/15)).re < 0 := by
    rw [conePhase_zero_re,show (5*(4*Real.pi/15)/2 : ℝ) = Real.pi-Real.pi/3 by ring,
      Real.cos_pi_sub,Real.cos_pi_div_three]
    norm_num
  obtain ⟨C,d,hC,hd,hZ⟩ := original_upper_recessive_column_exponential_bound (-1) hx₁ Z
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hNorm
    (tendsto_original_upperExterior_rotated_arg a) true hSign
  let D := kapaevRotationFrame 1
  let c := kapaevQuarterRotation 1 / kapaevRotation 1
  refine ⟨‖c‖*(2*‖D‖*C),d, by positivity, hd, ?_⟩
  filter_upwards [hZ] with t ht
  let z := kapaevPhysicalUpperRay a t
  let F := actualEntireMatrix (-1) x₁ (Z t)
  have hF : actualCyclicUpperFrame (-1) x z * exteriorLowerEntry =
      c • (D * (F * firstSpectralColumn)) := by
    simp only [actualCyclicUpperFrame,neg_neg,rotateActualEntireFrame,Matrix.smul_mul,mul_assoc,
      upperExterior_eigenRotation_read,c,D,F,x₁,Z,z]
  have hEq : ‖Z t‖ = ‖z‖ := by simp only [Z,z,norm_mul,norm_pow,norm_kapaevRotation_unit,one_pow,one_mul]
  rw [hF,norm_smul]
  calc
    _ ≤ ‖c‖*(2*‖D‖*‖F*firstSpectralColumn‖) := by gcongr; exact mat2_norm_mul_le _ _
    _ ≤ ‖c‖*(2*‖D‖*(C * ‖Z t‖ * Real.exp (-d * (Real.sqrt ‖Z t‖) ^ 5))) := by
      gcongr
      simpa [F] using ht
    _ = _ := by rw [hEq]; ring

/-- The earlier polynomial bound follows by forgetting exponential decay. -/
theorem original_upper_exterior_recessive_column {a : ℝ} (ha : 0 < a)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop,
      ‖actualCyclicUpperFrame (-1) x (kapaevPhysicalUpperRay a t) * exteriorLowerEntry‖ ≤
        C * ‖kapaevPhysicalUpperRay a t‖ := by
  obtain ⟨C, d, hC, hd, hB⟩ := original_upper_exterior_recessive_column_exponential ha hx
  refine ⟨C, hC, hB.mono fun t ht => ht.trans ?_⟩
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))

/-- The original second column on the true lower exterior saddle ray is read
from the second recessive column in its exact rotated normalization. -/
theorem original_lower_exterior_recessive_column_exponential {a : ℝ} (ha : 0 < a)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) :
    ∃ C d : ℝ, 0 ≤ C ∧ 0 < d ∧ ∀ᶠ t : ℝ in atTop,
      ‖actualCyclicUpperFrame 2 x (kapaevPhysicalLowerRay a t) * exteriorLowerEntry‖ ≤
        C * ‖kapaevPhysicalLowerRay a t‖ *
          Real.exp (-d * (Real.sqrt ‖kapaevPhysicalLowerRay a t‖) ^ 5) := by
  let x₂ := kapaevRotation (-2)*x
  have hx₂ : x₂ ∈ actualKapaevRegularSet 2 := actualKapaevRegularSet_inverse_rotation hx 2
  let Z (t : ℝ) := kapaevRotation (-2) ^ 3 * kapaevPhysicalLowerRay a t
  have hNorm : Tendsto (fun t : ℝ => ‖Z t‖) atTop atTop := by
    have h := exterior_rotation_norm_infinity ha (-2) (-Real.sqrt 3)
    simpa only [kapaevPhysicalLowerRay,neg_mul,Z] using h
  have hSign : 0 < (conePhase 0 (2*Real.pi/15)).re := by
    rw [conePhase_zero_re,show (5*(2*Real.pi/15)/2 : ℝ) = Real.pi/3 by ring,Real.cos_pi_div_three]
    norm_num
  obtain ⟨C,d,hC,hd,hZ⟩ := original_upper_recessive_column_exponential_bound 2 hx₂ Z
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hNorm
    (tendsto_original_lowerExterior_rotated_arg a) false hSign
  let D := kapaevRotationFrame (-2)
  let c := kapaevQuarterRotation (-2) / kapaevRotation (-2)
  refine ⟨‖c‖*(4*‖D‖*C*‖exteriorLowerEntry‖),d, by positivity, hd, ?_⟩
  filter_upwards [hZ] with t ht
  let z := kapaevPhysicalLowerRay a t
  let F := actualEntireMatrix 2 x₂ (Z t)
  have hF : actualCyclicUpperFrame 2 x z * exteriorLowerEntry =
      c • (D * ((F * secondSpectralColumn) * exteriorLowerEntry)) := by
    simp only [actualCyclicUpperFrame,rotateActualEntireFrame,Matrix.smul_mul,mul_assoc,
      lowerExterior_eigenRotation_read,one_mul,lowerExterior_select_projection,c,D,F,x₂,Z,z]
  have hEq : ‖Z t‖ = ‖z‖ := by simp only [Z,z,norm_mul,norm_pow,norm_kapaevRotation_unit,one_pow,one_mul]
  rw [hF,norm_smul]
  calc
    _ ≤ ‖c‖*(2*‖D‖*‖(F*secondSpectralColumn)*exteriorLowerEntry‖) := by
      gcongr
      exact mat2_norm_mul_le _ _
    _ ≤ ‖c‖*(2*‖D‖*(2*‖F*secondSpectralColumn‖*‖exteriorLowerEntry‖)) := by
      gcongr
      exact mat2_norm_mul_le _ _
    _ ≤ ‖c‖*(2*‖D‖*(2 * (C * ‖Z t‖ * Real.exp (-d * (Real.sqrt ‖Z t‖) ^ 5)) *
        ‖exteriorLowerEntry‖)) := by
      gcongr
      simpa [F] using ht
    _ = _ := by rw [hEq]; ring


/-- The earlier lower-arm polynomial bound follows by forgetting exponential decay. -/
theorem original_lower_exterior_recessive_column {a : ℝ} (ha : 0 < a)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop,
      ‖actualCyclicUpperFrame 2 x (kapaevPhysicalLowerRay a t) * exteriorLowerEntry‖ ≤
        C * ‖kapaevPhysicalLowerRay a t‖ := by
  obtain ⟨C, d, hC, hd, hB⟩ := original_lower_exterior_recessive_column_exponential ha hx
  refine ⟨C, hC, hB.mono fun t ht => ht.trans ?_⟩
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))



end WP.Analysis.PainleveKapaevSaddleActual
