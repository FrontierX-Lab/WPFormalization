import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpineDecay

/-! An explicit event on the residual forests. At a vertex with label x,
a successful test finds a branch reaching a label between -8x and -x. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

theorem restricted_hit (x : ℤ) (n : ℕ) :
    restrictedTotal (fun t => floorLabel t x ≤ 0) n ≤ hitMass x := by
  apply restricted_le
  exact (hit_mass x).congr_fun fun t => by simp [markedMass]

theorem restricted_union (P Q : Forest → Prop) (n : ℕ) :
    restrictedTotal (fun t => P t ∨ Q t) n ≤ restrictedTotal P n + restrictedTotal Q n := by
  classical
  unfold restrictedTotal
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro t _
  by_cases hp : P t <;> by_cases hq : Q t <;>
    simp [markedMass, hp, hq, (treeWeight_pos t).le]

theorem misses_low_decay {L x : ℤ} (hL : 0 ≤ L) (hx : 0 ≤ x) (F : Finset Forest) :
    (∑ t ∈ F, markedMass (fun u => survives (fun y r => -y < floorLabel r y) L u x) t) ≤
      4 / (((x : ℝ) + 1) * (x + 2)) * (((L : ℝ) + 1) / (x + 1)) ^ (1 / 36 : ℝ) := by
  refine survival_decay _ (by norm_num) (by norm_num) hL ?_ F hx
  intro y hy n
  have he : (fun t => -y < floorLabel t y) = (fun t => 0 < floorLabel t (2 * y)) := by
    funext t
    rw [two_mul, floor_shift]
    exact propext (by omega)
  rw [he]
  refine (restricted_floor (2 * y) n).trans ?_
  have h := far_tail (hL.trans_lt hy)
  unfold hitMass at h
  simp only [div_eq_mul_inv, mul_inv_rev] at h ⊢
  linarith only [h]

def missesBand (x : ℤ) (r : Forest) := -x < floorLabel r x ∨ floorLabel r x ≤ -(8 * x)

theorem band_cost {x : ℤ} (hx : 0 < x) (n : ℕ) :
    restrictedTotal (missesBand x) n ≤ 2 - 12 * (1 / 48) / (x : ℝ) ^ 2 := by
  have he : missesBand x = fun t =>
      0 < floorLabel t (2 * x) ∨ floorLabel t (9 * x) ≤ 0 := by
    funext t
    rw [missesBand, two_mul, show 9 * x = x + 8 * x by omega, floor_shift, floor_shift]
    exact propext (by omega)
  rw [he]
  refine (restricted_union _ _ n).trans ((add_le_add (restricted_floor _ n)
    (restricted_hit _ n)).trans ?_)
  have h₁ := far_tail hx
  have h₂ : hitMass (9 * x) ≤ 1 / (12 * (x : ℝ) ^ 2) := by
    have h : (0 : ℝ) < x := by exact_mod_cast hx
    rw [hit_formula (by omega)]
    push_cast
    field_simp
    nlinarith
  unfold hitMass at h₁
  simp only [div_eq_mul_inv, mul_inv_rev] at h₁ h₂ ⊢
  linarith only [h₁, h₂]

theorem misses_band_decay {L x : ℤ} (hL : 0 ≤ L) (hx : 0 ≤ x) (F : Finset Forest) :
    (∑ t ∈ F, markedMass (fun u => survives missesBand L u x) t) ≤
      4 / (((x : ℝ) + 1) * (x + 2)) * (((L : ℝ) + 1) / (x + 1)) ^ (1 / 48 : ℝ) :=
  survival_decay _ (by norm_num) (by norm_num) hL (fun _ hy => band_cost (hL.trans_lt hy)) F hx

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
