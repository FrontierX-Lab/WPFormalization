module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! A uniform near-origin comparison for a scalar normal Jacobi equation. -/

public section
set_option autoImplicit false
open Set

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

private theorem abs_sub_le_mul_of_hasDerivAt_le {T C : ℝ}
    {f g : ℝ → ℝ} (hD : ∀ x ∈ Icc 0 T, HasDerivAt f (g x) x)
    (hBound : ∀ x ∈ Icc 0 T, |g x| ≤ C) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |f t - f 0| ≤ C * t := by
  rcases ht.1.eq_or_lt with hZero | hPos
  · simp [← hZero]
  have hSub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hCont : ContinuousOn f (Icc 0 t) :=
    fun x hx ↦ (hD x (hSub hx)).continuousAt.continuousWithinAt
  obtain ⟨a, ha, hEq⟩ := exists_hasDerivAt_eq_slope f g hPos hCont
    (fun x hx ↦ hD x (hSub ⟨hx.1.le, hx.2.le⟩))
  rw [sub_zero, eq_div_iff hPos.ne'] at hEq
  rw [← hEq, abs_mul, abs_of_nonneg ht.1]
  exact mul_le_mul_of_nonneg_right (hBound a (hSub ⟨ha.1.le, ha.2.le⟩)) ht.1

/-- A unit-normalized scalar Jacobi field has derivative between (1/2)
and (3/2) on a curvature-controlled interval. Its coefficient therefore
has exactly the same near-origin order as the radial time. -/
public theorem scalar_jacobi_smallInterval {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hSmall : K * R ^ 2 ≤ 1 / 4) {b b' κ : ℝ → ℝ}
    (hFirst : ∀ t ∈ Icc 0 R, HasDerivAt b (b' t) t)
    (hSecond : ∀ t ∈ Icc 0 R, HasDerivAt b' (-κ t * b t) t)
    (hCurvature : ∀ t ∈ Icc 0 R, |κ t| ≤ K) (hZero : b 0 = 0) (hOne : b' 0 = 1)
    {t : ℝ} (ht : t ∈ Icc 0 R) :
    (1 / 2 ≤ b' t ∧ b' t ≤ 3 / 2) ∧ (t / 2 ≤ b t ∧ b t ≤ 3 / 2 * t) := by
  have hCont : ContinuousOn (fun a ↦ |b' a|) (Icc 0 R) :=
    fun a ha ↦ (hSecond a ha).continuousAt.abs.continuousWithinAt
  obtain ⟨x, hx, hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hR⟩ hCont
  let M := |b' x|
  have hM : 0 ≤ M := abs_nonneg _
  have hMmax (a : ℝ) (ha : a ∈ Icc 0 R) : |b' a| ≤ M := hMax ha
  have hBound (a : ℝ) (ha : a ∈ Icc 0 R) : |b a| ≤ M * R := by
    have ha' := abs_sub_le_mul_of_hasDerivAt_le hFirst hMmax ha
    rw [hZero, sub_zero] at ha'
    exact ha'.trans (mul_le_mul_of_nonneg_left ha.2 hM)
  have hDiff (a : ℝ) (ha : a ∈ Icc 0 R) : |b' a - 1| ≤ (K * R ^ 2) * M := by
    have hb := abs_sub_le_mul_of_hasDerivAt_le hSecond (fun x hx ↦ by
        rw [abs_mul, abs_neg]
        exact mul_le_mul (hCurvature x hx) (hBound x hx) (abs_nonneg _) hK) ha
    rw [hOne] at hb
    calc
      |b' a - 1| ≤ K * (M * R) * a := hb
      _ ≤ K * (M * R) * R := mul_le_mul_of_nonneg_left ha.2 (by positivity)
      _ = (K * R ^ 2) * M := by ring
  have hDx := (hDiff x hx).trans (mul_le_mul_of_nonneg_right hSmall hM)
  have hMtwo : M ≤ 2 := by
    have hTriangle : M ≤ |b' x - 1| + 1 := by
      dsimp [M]
      simpa only [sub_add_cancel, abs_one] using (abs_add_le (b' x - 1) 1)
    linarith
  have hRange (a : ℝ) (ha : a ∈ Icc 0 R) : 1 / 2 ≤ b' a ∧ b' a ≤ 3 / 2 := by
    have hHalf : |b' a - 1| ≤ 1 / 2 := by
      calc
        |b' a - 1| ≤ (K * R ^ 2) * M := hDiff a ha
        _ ≤ (1 / 4) * M := mul_le_mul_of_nonneg_right hSmall hM
        _ ≤ 1 / 2 := by linarith
    obtain ⟨hLeft, hRight⟩ := abs_le.mp hHalf
    exact ⟨by linarith, by linarith⟩
  refine ⟨hRange t ht, ?_⟩
  rcases ht.1.eq_or_lt with hEq | hPos
  · simp [← hEq, hZero]
  have hSub : Icc 0 t ⊆ Icc 0 R := Icc_subset_Icc_right ht.2
  have hBcont : ContinuousOn b (Icc 0 t) :=
    fun a ha ↦ (hFirst a (hSub ha)).continuousAt.continuousWithinAt
  obtain ⟨a, ha, hEq⟩ := exists_hasDerivAt_eq_slope b b' hPos hBcont
    (fun a ha ↦ hFirst a (hSub ⟨ha.1.le, ha.2.le⟩))
  rw [hZero, sub_zero, sub_zero] at hEq
  rw [eq_div_iff hPos.ne'] at hEq
  obtain ⟨hL, hU⟩ := hRange a (hSub ⟨ha.1.le, ha.2.le⟩)
  rw [← hEq, div_eq_mul_inv, mul_comm t]
  exact ⟨mul_le_mul_of_nonneg_right (by simpa only [one_div] using hL) hPos.le,
    mul_le_mul_of_nonneg_right hU hPos.le⟩

end WP.V5.Geometry.ConformalNormal.MetricConstruction
