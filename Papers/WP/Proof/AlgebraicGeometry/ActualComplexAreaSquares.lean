import Papers.WP.Proof.AlgebraicGeometry.ActualComplexRealPotential

/-! The curvature of a finite sum of real squares detects any direction seen
by a first derivative at a common zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
namespace Area

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Type} [Fintype A] {x : E} {f : E → ℝ} (a : A → E → ℝ)

theorem acceleration
    (h : f =ᶠ[𝓝 x] fun y => ∑ i, a i y * a i y)
    (ha : ∀ᶠ y in 𝓝 x, ∀ i, ContDiffAt ℝ ∞ (a i) y)
    (hz : ∀ i, a i x = 0) (u : E) :
    fderiv ℝ (fun y => fderiv ℝ f y u) x u =
      ∑ i, 2 * (fderiv ℝ (a i) x u) ^ 2 := by
  have hd : (fun y => fderiv ℝ f y u) =ᶠ[𝓝 x]
      fun y => ∑ i, 2 * a i y * fderiv ℝ (a i) y u := by
    filter_upwards [eventually_eventually_nhds.mpr h, ha] with y he hy
    have H (i : A) := ((hy i).differentiableAt (by simp)).hasFDerivAt
    rw [Filter.EventuallyEq.fderiv_eq he, (HasFDerivAt.fun_sum
      (u := Finset.univ) (fun i _ => (H i).fun_mul (H i))).fderiv,
      sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp [two_mul, add_mul]
  have hd' (i : A) : ContDiffAt ℝ ∞ (fderiv ℝ (a i)) x :=
    (ha.self_of_nhds i).fderiv_right (by simp)
  have H (i : A) := ((ha.self_of_nhds i).differentiableAt (by simp)).hasFDerivAt
  have G (i : A) := ((hd' i).differentiableAt (by simp)).clm_apply (differentiableAt_const u)
  rw [hd.fderiv_eq, (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    ((H i).const_mul 2).fun_mul (G i).hasFDerivAt)).fderiv, sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [hz]
  ring

theorem detects (J : E →L[ℝ] E) (hJ : ∀ w, J (J w) = -w)
    (hf : ContDiffAt ℝ ∞ f x) (h : f =ᶠ[𝓝 x] fun y => ∑ i, a i y * a i y)
    (ha : ∀ᶠ y in 𝓝 x, ∀ i, ContDiffAt ℝ ∞ (a i) y)
    (hz : ∀ i, a i x = 0) {u : E} (hu : ∃ i, fderiv ℝ (a i) x u ≠ 0) :
    extDeriv (Moving.dc J f) x ![u, J u] ≠ 0 := by
  rw [Moving.dc_two J hf, hJ]
  simp only [map_neg, fderiv_fun_neg, neg_apply, acceleration a h ha hz]
  apply mul_ne_zero (by positivity)
  obtain ⟨i, hi⟩ := hu
  have hp : 0 < ∑ i, 2 * (fderiv ℝ (a i) x u) ^ 2 :=
    Finset.sum_pos' (fun _ _ => by positivity)
      ⟨i, Finset.mem_univ _, mul_pos (by norm_num) (sq_pos_of_ne_zero hi)⟩
  have hn : 0 ≤ ∑ i, 2 * (fderiv ℝ (a i) x (J u)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  linarith

end Area
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
