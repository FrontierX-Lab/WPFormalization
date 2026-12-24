import Papers.WP.Proof.Local.AngularSimplexCyclic
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualCotangentSimplex

/-! A uniform cancellation bound for the three terms of the smooth cotangent sum. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

def damp (e x : ℝ) := Real.sin x ^ 2 + e

def crossTerm (x y : ℝ) := (Real.sin x * Real.cos x) * (Real.sin y * Real.cos y)

theorem cyclic_numerator {e x y z : ℝ} (he : 0 < e)
    (hx : 0 < Real.sin x) (hy : 0 < Real.sin y) (hz : 0 < Real.sin z)
    (hid : Real.cot x * Real.cot y + Real.cot y * Real.cot z + Real.cot z * Real.cot x = 1) :
    cyclicCotangent e x y z * (damp e x * damp e y * damp e z) =
      Real.sin x ^ 2 * Real.sin y ^ 2 * Real.sin z ^ 2 +
        e * (crossTerm x y + crossTerm y z + crossTerm z x) := by
  have hpair (a b c : ℝ) :
      actualRegularizedCotangent e a * actualRegularizedCotangent e b *
        (damp e a * damp e b * damp e c) = crossTerm a b * damp e c := by
    unfold actualRegularizedCotangent crossTerm damp
    field_simp
  have h := hid
  simp only [Real.cot_eq_cos_div_sin] at h
  field_simp at h
  rw [cyclicCotangent,add_mul,add_mul,hpair,
    show damp e x * damp e y * damp e z = damp e y * damp e z * damp e x by ring,
    hpair,show damp e y * damp e z * damp e x = damp e z * damp e x * damp e y by ring,hpair]
  unfold damp crossTerm
  linear_combination Real.sin x * Real.sin y * Real.sin z * h

theorem crossTerm_le {d : ℝ} (x y : ℝ) (hx : |Real.sin x| ≤ d) (hy : |Real.sin y| ≤ d) :
    |crossTerm x y| ≤ d^2 := by
  have h (u : ℝ) (hu : |Real.sin u| ≤ d) : |Real.sin u * Real.cos u| ≤ d := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hu
  rw [crossTerm,abs_mul,sq]
  exact mul_le_mul (h x hx) (h y hy) (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem cyclic_bound {e x y z d : ℝ} (he : 0 < e) (hd : 0 < d)
    (hx : 0 < Real.sin x) (hy : 0 < Real.sin y) (hz : 0 < Real.sin z)
    (hX : Real.sin x ≤ d) (hY : Real.sin y ≤ d) (hZ : Real.sin z ≤ d)
    (h₁ : d / Real.pi ≤ Real.sin y) (h₂ : d / Real.pi ≤ Real.sin z)
    (hid : Real.cot x * Real.cot y + Real.cot y * Real.cot z + Real.cot z * Real.cot x = 1) :
    |cyclicCotangent e x y z| ≤ 1 + 3 * Real.pi^4 / d^2 := by
  let D := damp e x * damp e y * damp e z
  have hD : 0 < D := by unfold D damp; positivity
  have hLow : e * (d / Real.pi)^2 * (d / Real.pi)^2 ≤ D := by
    have h₃ : e ≤ damp e x := le_add_of_nonneg_left (sq_nonneg _)
    have h₄ : (d / Real.pi)^2 ≤ damp e y := (pow_le_pow_left₀ (by positivity) h₁ 2).trans
      (le_add_of_nonneg_right he.le)
    have h₅ : (d / Real.pi)^2 ≤ damp e z := (pow_le_pow_left₀ (by positivity) h₂ 2).trans
      (le_add_of_nonneg_right he.le)
    unfold D
    gcongr <;> unfold damp <;> positivity
  have hP : Real.sin x^2 * Real.sin y^2 * Real.sin z^2 ≤ D := by
    unfold D damp
    gcongr <;> linarith
  apply (mul_le_mul_iff_left₀ hD).mp
  rw [← abs_of_pos hD,← abs_mul,abs_of_pos hD]
  rw [show D = _ from rfl,cyclic_numerator he hx hy hz hid,add_mul,one_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rwa [abs_of_nonneg (by positivity)]
  rw [abs_mul,abs_of_pos he]
  have hx' := (abs_of_pos hx).le.trans hX
  have hy' := (abs_of_pos hy).le.trans hY
  have hz' := (abs_of_pos hz).le.trans hZ
  have ha := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    (crossTerm_le x y hx' hy') (crossTerm_le y z hy' hz'))) (crossTerm_le z x hz' hx'))
  refine (mul_le_mul_of_nonneg_left ha he.le).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left hLow (show 0 ≤ 3 * Real.pi^4 / d^2 by positivity))
  apply le_of_eq
  field_simp
  ring

end WP.V5.Brownian.StationaryAnalytic
