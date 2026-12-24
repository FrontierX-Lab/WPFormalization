import Papers.WP.Proof.Analysis.Cohomology.DifferentialAlgebra

/-! Every actual form degree is faithfully represented in the total algebra.
The higher components vanish by real dimension, not by an imposed relation. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveWedge
open ProjectiveDeRham ExteriorCoefficients

def degreeForm : (n : ℕ) → atlasForms n → TotalForm
  | 0, a => (a, 0, 0)
  | 1, a => (0, a, 0)
  | 2, a => (0, 0, a)
  | _ + 3, _ => 0

@[simp] theorem degreeForm_zero (n : ℕ) : degreeForm n 0 = 0 := by
  match n with
  | 0 | 1 | 2 | _ + 3 => rfl

theorem degreeForm_injective (n : ℕ) : Function.Injective (degreeForm n) := by
  intro a b h
  match n with
  | 0 => exact congrArg (fun x : TotalForm => x.1) h
  | 1 => exact congrArg (fun x : TotalForm => x.2.1) h
  | 2 => exact congrArg (fun x : TotalForm => x.2.2) h
  | k + 3 =>
    exact (atlasForm_high_degree_eq_zero (by omega : 2 < k + 3) a).trans
      (atlasForm_high_degree_eq_zero (by omega : 2 < k + 3) b).symm

theorem degreeForm_high {n : ℕ} (hn : 2 < n) (a : atlasForms n) : degreeForm n a = 0 := by
  rw [atlasForm_high_degree_eq_zero hn a, degreeForm_zero]

/-- Total multiplication restricts to the true degree-indexed exterior product. -/
theorem degreeForm_wedge (n m : ℕ) (a : atlasForms n) (b : atlasForms m) :
    degreeForm (n + m) (wedge n m a b) = degreeForm n a * degreeForm m b := by
  by_cases hn : 2 < n
  · rw [degreeForm_high (by omega), degreeForm_high hn, zero_mul]
  by_cases hm : 2 < m
  · rw [degreeForm_high (by omega), degreeForm_high hm, mul_zero]
  have hn' : n ≤ 2 := by omega
  have hm' : m ≤ 2 := by omega
  interval_cases n <;> interval_cases m <;>
    apply evaluate_injective <;> rw [evaluate_mul] <;> funext i z <;>
    change evaluate _ i z = evaluate _ i z * evaluate _ i z <;>
    apply Coeff2.ext <;>
    simp [degreeForm, wedge, castForm, evaluate, scalarProduct, localScalarProduct,
      scalarCoefficient, zeroValue, wedgeOne, localOneWedge, oneWedge_apply, smul_eq_mul] <;> ring

/-- The total differential restricts to the actual exterior derivative in every degree. -/
theorem degreeForm_differential (n : ℕ) (a : atlasForms n) :
    totalDifferential (degreeForm n a) = degreeForm (n + 1) (atlasDifferential n a) := by
  match n with
  | 0 =>
    change (0, atlasDifferential 0 a, atlasDifferential 1 0) = (0, atlasDifferential 0 a, 0)
    rw [map_zero]
  | 1 =>
    change (0, atlasDifferential 0 0, atlasDifferential 1 a) = (0, 0, atlasDifferential 1 a)
    rw [map_zero]
  | 2 =>
    change (0, atlasDifferential 0 0, atlasDifferential 1 0) = (0, 0, 0)
    simp only [map_zero]
  | _ + 3 => exact map_zero totalDifferential

end WP.Geometry.ProjectiveWedge
