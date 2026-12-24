import Papers.WP.Proof.RandomGeometry.V5Dense.PositiveMomentRadius

noncomputable section
set_option autoImplicit false
namespace WP.V5.DensePositiveMoments
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseCapCount
open scoped Topology

/-- The original w_k at two physical radii share exactly the same actual
volume coefficients. -/
theorem actual_weight_radius_ratio (P : PsiTheory) (j : ℕ) (x y : ℝ) (hy : y ≠ 0) :
    generalPlanarTypeWeight P (j+2) x=generalPlanarTypeWeight P (j+2) y*(x/y)^j := by
  rw [general_planar_type_weight_add_two,general_planar_type_weight_add_two,div_pow]
  field_simp [hy]

/-- Positive-radius comparison for the paper's ACTUAL M_a. This proves
summability before taking the infinite sum, avoiding any default tsum value.
The integer N is fixed before x and only controls the fixed real order a. -/
theorem actual_moment_radius_comparison (P : PsiTheory) (a : ℝ) (ha : 2 ≤ a)
    (N : ℕ) (hN : 2 ≤ N) (haN : a-2 ≤ (N : ℝ)) (x : ℝ)
    (hx : x ∈ Ico (0 : ℝ) xCritical) :
    Summable (fun j : ℕ => Real.rpow ((j : ℝ)+1) a*generalPlanarTypeWeight P (j+2) x) ∧
      areaMoment P a x ≤ ((N : ℝ)/(1-x/((x+xCritical)/2)))^(a-2)*areaMoment P 2 ((x+xCritical)/2) := by
  let y := (x+xCritical)/2
  let r := x/y
  have hy : y ∈ Ioo (0 : ℝ) xCritical := by dsimp [y];constructor <;> linarith [Analysis.critical_x_pos,hx.1,hx.2]
  have hr : r ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg hx.1 hy.1.le,(div_lt_one hy.1).mpr (by dsimp [y];linarith [hx.2])⟩
  let B := ((N : ℝ)/(1-r))^(a-2)
  have hB : 0 ≤ B := Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hr.2).le) _
  have hterm (j : ℕ) :
      Real.rpow ((j : ℝ)+1) a*generalPlanarTypeWeight P (j+2) x ≤
      B*(((j : ℝ)+1)^2*generalPlanarTypeWeight P (j+2) y) := by
    have he : ((j : ℝ)+1)^a=((j : ℝ)+1)^2*((j : ℝ)+1)^(a-2) := by
      calc
        _=((j : ℝ)+1)^((2 : ℝ)+(a-2)) := by congr 1;ring
        _=((j : ℝ)+1)^(2 : ℝ)*((j : ℝ)+1)^(a-2) := Real.rpow_add (by positivity) _ _
        _=_ := by rw [Real.rpow_two]
    have hpoint := rpow_geometric_bound (a-2) (by linarith) N hN haN r hr j
    have hw : 0 ≤ ((j : ℝ)+1)^2*generalPlanarTypeWeight P (j+2) y :=
      mul_nonneg (sq_nonneg _) (general_planar_type_weight_nonneg P _ _ hy.1.le)
    rw [Real.rpow_eq_pow,he,actual_weight_radius_ratio P j x y hy.1.ne']
    change (((j : ℝ)+1)^2*((j : ℝ)+1)^(a-2))*(generalPlanarTypeWeight P (j+2) y*r^j) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hpoint hw]
  have hsumR := (momentTwo_summable P y ⟨hy.1.le,hy.2⟩).mul_left B
  have hs : Summable (fun j : ℕ => Real.rpow ((j : ℝ)+1) a*generalPlanarTypeWeight P (j+2) x) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (general_planar_type_weight_nonneg P _ _ hx.1)) hterm hsumR
  have hsum := hs.tsum_le_tsum hterm hsumR
  rw [tsum_mul_left,← areaMoment_two_eq] at hsum
  exact ⟨hs,hsum⟩

/-- The comparison radius loses at most a factor2 in the true critical
deficit. This gives the optimal epsilon power for every fixed real a. -/
theorem half_radius_deficit_comparison (x : ℝ) (hx : x ∈ Ico (0 : ℝ) xCritical) :
    (1-x/xCritical)/2 ≤ 1-x/((x+xCritical)/2) := by
  let y := (x+xCritical)/2
  have hy : 0 < y := by dsimp [y];linarith [Analysis.critical_x_pos,hx.1,hx.2]
  have hyc : y ≤ xCritical := by dsimp [y];linarith [hx.2]
  have he : (1-x/xCritical)/2=(xCritical-x)/(2*xCritical) := by field_simp [Analysis.critical_x_pos.ne'] <;> ring
  have hr : 1-x/y=(xCritical-x)/(2*y) := by dsimp [y];field_simp [show x+xCritical ≠ 0 by linarith [hx.1,Analysis.critical_x_pos]] <;> ring
  change (1-x/xCritical)/2 ≤ 1-x/y
  rw [he,hr]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hx.2.le) (mul_pos (by norm_num) hy)
    (by linarith)

/-- Source moment comparison in the literal critical deficit, with N and
its constant before the physical radius. -/
theorem actual_moment_deficit_comparison (P : PsiTheory) (a : ℝ) (ha : 2 ≤ a)
    (N : ℕ) (hN : 2 ≤ N) (haN : a-2 ≤ (N : ℝ)) (x : ℝ)
    (hx : x ∈ Ico (0 : ℝ) xCritical) :
    areaMoment P a x ≤ (2*(N : ℝ)/(1-x/xCritical))^(a-2)*areaMoment P 2 ((x+xCritical)/2) := by
  have hy : (x+xCritical)/2 ∈ Ico (0 : ℝ) xCritical := by constructor <;> linarith [Analysis.critical_x_pos,hx.1,hx.2]
  have hε : 0 < 1-x/xCritical := sub_pos.mpr ((div_lt_one Analysis.critical_x_pos).mpr hx.2)
  have hδ := half_radius_deficit_comparison x hx
  have hδp : 0 < 1-x/((x+xCritical)/2) := (half_pos hε).trans_le hδ
  have hfrac : (N : ℝ)/(1-x/((x+xCritical)/2)) ≤ 2*(N : ℝ)/(1-x/xCritical) := by
    have hh := div_le_div_of_nonneg_left (Nat.cast_nonneg N) (half_pos hε) hδ
    simpa only [div_div,div_div_eq_mul_div,mul_comm] using hh
  have hp := Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hδp.le) hfrac (by linarith : 0 ≤ a-2)
  exact (actual_moment_radius_comparison P a ha N hN haN x hx).2.trans
    (mul_le_mul_of_nonneg_right hp (areaMoment_two_ge_one P _ hy |>.trans' (by norm_num : (0 : ℝ) ≤ 1)))

#print axioms actual_weight_radius_ratio
#print axioms actual_moment_radius_comparison
#print axioms half_radius_deficit_comparison
#print axioms actual_moment_deficit_comparison
end WP.V5.DensePositiveMoments
