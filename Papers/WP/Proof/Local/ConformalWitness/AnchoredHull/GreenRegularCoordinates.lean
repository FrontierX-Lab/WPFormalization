import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenGradient
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Actual regular Green levels have ordinary coordinates with the Green
value as one coordinate. The coordinate choice is made at the true
differential on the original surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open Set Metric Filter
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

private theorem level_derivative_injective (L : ℂ →L[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ A : ℂ →L[ℝ] ℝ, Function.Injective (L.prod A) := by
  by_cases h : L 1 = 0
  · have hI : L Complex.I ≠ 0 := fun hi =>
      hL ((complex_partial_eq_zero_iff L).mp (by simp [h, hi]))
    refine ⟨Complex.reCLM, fun x y hxy => sub_eq_zero.mp ?_⟩
    let D := L.prod Complex.reCLM
    have hZ : D (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hRe : (x - y).re = 0 := congrArg Prod.snd hZ
    have hDer : L (x - y) = 0 := congrArg Prod.fst hZ
    have hRep : x - y = (x - y).im • Complex.I := by
      have he := Complex.re_add_im (x - y)
      rw [hRe, Complex.ofReal_zero, zero_add] at he
      rw [Complex.real_smul]
      exact he.symm
    rw [hRep, map_smul, smul_eq_mul, mul_eq_zero] at hDer
    calc
      x - y = (x - y).im • Complex.I := hRep
      _ = 0 := by rw [hDer.resolve_right hI, zero_smul]
  · refine ⟨Complex.imCLM, fun x y hxy => sub_eq_zero.mp ?_⟩
    let D := L.prod Complex.imCLM
    have hZ : D (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hIm : (x - y).im = 0 := congrArg Prod.snd hZ
    have hDer : L (x - y) = 0 := congrArg Prod.fst hZ
    have hRep : x - y = (x - y).re • (1 : ℂ) := by
      have he := Complex.re_add_im (x - y)
      rw [hIm, Complex.ofReal_zero, zero_mul, add_zero] at he
      rw [Complex.real_smul, mul_one]
      exact he.symm
    rw [hRep, map_smul, smul_eq_mul, mul_eq_zero] at hDer
    calc
      x - y = (x - y).re • (1 : ℂ) := hRep
      _ = 0 := by rw [hDer.resolve_right h, zero_smul]

/-- A pair of actual functions with independent derivatives supplies both
coordinates of the local inverse chart. -/
theorem exists_real_regular_pair_chart (u v : ℂ → ℝ) (z : ℂ)
    (hU : ContDiffAt ℝ 1 u z) (hV : ContDiffAt ℝ 1 v z)
    (hInj : Function.Injective ((fderiv ℝ u z).prod (fderiv ℝ v z))) :
    ∃ e : OpenPartialHomeomorph ℂ (ℝ × ℝ),
      z ∈ e.source ∧ (∀ w : ℂ, e w = (u w, v w)) ∧
      ContDiffAt ℝ 1 e.symm (e z) := by
  let D := (fderiv ℝ u z).prod (fderiv ℝ v z)
  have hDim : Module.finrank ℝ ℂ = Module.finrank ℝ (ℝ × ℝ) := by
    rw [Complex.finrank_real_complex, Module.finrank_prod, Module.finrank_self]
  have hSurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hInj
  let E := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hInj)
    (LinearMap.range_eq_top.mpr hSurj)
  let F (w : ℂ) := (u w, v w)
  have hD : HasFDerivAt F (E : ℂ →L[ℝ] ℝ × ℝ) z := by
    change HasFDerivAt F D z
    exact (hU.differentiableAt (by norm_num)).hasFDerivAt.prodMk
      (hV.differentiableAt (by norm_num)).hasFDerivAt
  have hF : ContDiffAt ℝ 1 F z := hU.prodMk hV
  let e := hF.toOpenPartialHomeomorph F hD (by norm_num)
  have hz : z ∈ e.source := hF.mem_toOpenPartialHomeomorph_source hD (by norm_num)
  refine ⟨e, hz, fun w => rfl, ?_⟩
  apply e.contDiffAt_symm (f₀' := E) (e.map_source hz)
  · rw [e.left_inv hz]
    exact hD
  · rw [e.left_inv hz]
    exact hF

/-- An original real regular value function on the plane is the first
coordinate of an actual locally invertible C¹ chart. -/
theorem exists_real_regular_level_chart_with_coordinates (u : ℂ → ℝ) (z : ℂ)
    (hDiff : ContDiffAt ℝ 1 u z) (hNZ : fderiv ℝ u z ≠ 0) :
    ∃ (A : ℂ →L[ℝ] ℝ) (e : OpenPartialHomeomorph ℂ (ℝ × ℝ)),
      z ∈ e.source ∧ (∀ w : ℂ, e w = (u w, A w)) ∧
      ContDiffAt ℝ 1 e.symm (e z) := by
  obtain ⟨A, hA⟩ := level_derivative_injective (fderiv ℝ u z) hNZ
  have hDer : fderiv ℝ A z = A := A.hasFDerivAt.fderiv
  have hInj : Function.Injective ((fderiv ℝ u z).prod (fderiv ℝ A z)) := hDer.symm ▸ hA
  exact ⟨A, exists_real_regular_pair_chart u A z hDiff A.contDiff.contDiffAt hInj⟩

theorem exists_real_regular_level_chart (u : ℂ → ℝ) (z : ℂ)
    (hDiff : ContDiffAt ℝ 1 u z) (hNZ : fderiv ℝ u z ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ (ℝ × ℝ),
      z ∈ e.source ∧ (∀ w : ℂ, (e w).1 = u w) ∧
      ContDiffAt ℝ 1 e.symm (e z) := by
  obtain ⟨A, e, hz, hE, hC⟩ := exists_real_regular_level_chart_with_coordinates u z hDiff hNZ
  exact ⟨e, hz, fun w => congrArg Prod.fst (hE w), hC⟩

/-- The upper half-plane metric is locally Lipschitz in its genuine
Euclidean chart on each strip bounded away from height zero. -/
theorem hyperbolic_dist_le_euclidean_of_height (c : ℝ) (hc : 0 < c) (z w : ℍ)
    (hz : c ≤ z.im) (hw : c ≤ w.im) : dist z w ≤ c⁻¹ * dist (z : ℂ) (w : ℂ) := by
  have hs : c ≤ Real.sqrt (z.im * w.im) := by
    have hm := mul_le_mul hz hw hc.le z.im_pos.le
    simpa only [Real.sqrt_mul_self hc.le] using Real.sqrt_le_sqrt hm
  have hh : 0 < Real.sqrt (z.im * w.im) := hc.trans_le hs
  let D := dist (z : ℂ) (w : ℂ)
  have hD : 0 ≤ D := dist_nonneg
  have hArs : Real.arsinh (D / (2 * Real.sqrt (z.im * w.im))) ≤
      D / (2 * Real.sqrt (z.im * w.im)) := by
    apply Real.sinh_le_sinh.mp
    rw [Real.sinh_arsinh]
    exact Real.self_le_sinh_iff.mpr (by positivity)
  have he : 2 * (D / (2 * Real.sqrt (z.im * w.im))) ≤ c⁻¹ * D := by
    calc
      _ = D / Real.sqrt (z.im * w.im) := by ring
      _ ≤ D / c := div_le_div_of_nonneg_left hD hc hs
      _ = _ := by rw [div_eq_mul_inv, mul_comm]
  rw [UpperHalfPlane.dist_eq]
  exact (mul_le_mul_of_nonneg_left hArs (by norm_num)).trans he

end WP.V5.Local.ConformalWitness.AnchoredHull
