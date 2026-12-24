import Papers.WP.Proof.Statements.V5.DenseGeometry.Parameters
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
set_option autoImplicit false
namespace WP.V5.DenseCapCount
open WP.RandomGeometry Set Filter
open WP.V5.DenseGeometry
open scoped Topology

/-- The original second area moment is genuinely summable at every
interior physical cusp weight; no moment is supplied as a field. -/
theorem momentTwo_summable (P : PsiTheory) (x : ℝ) (hx : x ∈ Ico (0 : ℝ) xCritical) :
    Summable (fun j : ℕ => ((j : ℝ) + 1)^2 * generalPlanarTypeWeight P (j+2) x) := by
  let r : ℝ := x/xCritical
  have hxc : 0 < xCritical := Analysis.xCritical_pos_parameter
  have hr : 0 ≤ r := div_nonneg hx.1 hxc.le
  have hr1 : r < 1 := (div_lt_one hxc).mpr hx.2
  have hrnorm : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr] using hr1
  have h0 : Summable (fun j : ℕ => r^j) := summable_geometric_of_norm_lt_one hrnorm
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hrnorm
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hrnorm
  have hpoly : Summable (fun j : ℕ => ((j : ℝ)+1)^2*r^j) := by
    apply ((h2.add (h1.mul_left 2)).add h0).congr
    intro j
    simp only [pow_one]
    ring
  let A : ℝ := ∑' j : ℕ, primitivePlanarWeight P (j+2)*xCritical^j
  have hcrit := primitive_planar_critical_summable P
  have hnonneg : ∀ j : ℕ, 0 ≤ primitivePlanarWeight P (j+2)*xCritical^j :=
    fun j => mul_nonneg (primitive_planar_weight_nonneg P j) (pow_nonneg hxc.le j)
  have ha : ∀ j : ℕ, primitivePlanarWeight P (j+2)*xCritical^j ≤ A := by
    intro j
    exact hcrit.le_tsum j (fun _ _ => hnonneg _)
  apply Summable.of_nonneg_of_le
    (fun j => mul_nonneg (sq_nonneg _) (general_planar_type_weight_nonneg P _ _ hx.1)) _
    (hpoly.mul_left (2*A))
  intro j
  have hp : x^j = xCritical^j*r^j := by dsimp [r];rw [div_pow];field_simp
  rw [general_planar_type_weight_add_two, hp]
  nlinarith [mul_le_mul_of_nonneg_right (ha j) (mul_nonneg (sq_nonneg ((j : ℝ)+1)) (pow_nonneg hr j))]

/-- Identification with the literal areaMoment normalization (no 1/2). -/
theorem areaMoment_two_eq (P : PsiTheory) (x : ℝ) :
    areaMoment P 2 x = ∑' j : ℕ, ((j : ℝ)+1)^2*generalPlanarTypeWeight P (j+2) x := by
  unfold areaMoment
  congr 1
  funext j
  congr 1
  exact Real.rpow_two _

/-- Its first actual term is one, so the model denominator is positive. -/
theorem areaMoment_two_ge_one (P : PsiTheory) (x : ℝ) (hx : x ∈ Ico (0 : ℝ) xCritical) :
    1 ≤ areaMoment P 2 x := by
  rw [areaMoment_two_eq]
  have h := (momentTwo_summable P x hx).le_tsum 0
    (fun j _ => mul_nonneg (sq_nonneg _) (general_planar_type_weight_nonneg P _ _ hx.1))
  simpa using h

/-- Finite growing cusp-type bands are bounded by the SAME actual M2. -/
theorem finite_weighted_types_le_momentTwo (P : PsiTheory) (x : ℝ)
    (hx : x ∈ Ico (0 : ℝ) xCritical) (K : Finset ℕ) :
    (∑ k ∈ K, ((k : ℝ)-1)^2*generalPlanarTypeWeight P k x) ≤ areaMoment P 2 x := by
  have hs : Summable (fun k : ℕ => ((k : ℝ)-1)^2*generalPlanarTypeWeight P k x) := by
    apply (summable_nat_add_iff 2).mp
    convert momentTwo_summable P x hx using 1
    ext j
    push_cast
    ring
  have hnorm := hs.sum_add_tsum_nat_add 2
  have heq : (∑' k : ℕ, ((k : ℝ)-1)^2*generalPlanarTypeWeight P k x) = areaMoment P 2 x := by
    rw [← hnorm, areaMoment_two_eq]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, general_planar_type_weight_zero,
      general_planar_type_weight_one, mul_zero, zero_add]
    congr 1
    funext j
    push_cast
    ring
  rw [← heq]
  exact hs.sum_le_tsum K (fun k _ => mul_nonneg (sq_nonneg _)
    (general_planar_type_weight_nonneg P _ _ hx.1))

#print axioms momentTwo_summable
#print axioms areaMoment_two_eq
#print axioms areaMoment_two_ge_one
#print axioms finite_weighted_types_le_momentTwo
end WP.V5.DenseCapCount
