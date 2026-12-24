import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextWindowFinite

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.Analysis WP.Analysis.PositiveProduct Filter
open scoped _root_.Topology

/-- Exact weighted order preservation through the full regular kernel. -/
theorem window_limit (Y : ℝ) (hy : Y ∈ Set.Ico 0 y₀)
    {d n : ℕ} {W : ℕ → ℝ} (hd : 10 ≤ d) (hn : n + 6 ≤ d) (h : WindowShape d n W)
    (hb : 0 ≤ ratioWeight (rowWeightBase d) (n + 1)) :
    ratioWeight (rowWeightBase d) (n + 1) * poleRow (theta Y) W (n + 2) *
      poleRow (theta Y) W n ≤
      ratioWeight (rowWeightBase d) n * poleRow (theta Y) W (n + 1) ^ 2 := by
  obtain ⟨q, hm, hp, hf, _, _, hprod⟩ := kernel_zeros.2.2.2.2.2 Y hy
  have hr := r_pos Y hy
  let A := fun j => q j / r Y
  have ha (j) : 0 < A j := div_pos (hp _) hr
  have hle (j) : A 0 ≤ A j :=
    div_le_div_of_nonneg_right (hm.monotone (Nat.zero_le _)) hr.le
  have hq := reciprocal_summable_of_positive_product q hp (fun z => K Y z / (a Y : ℂ)) hprod
  have hsum : Summable (fun j => 1 / A j) := by
    convert hq.mul_left (r Y) using 1
    funext j
    simp [A, div_eq_mul_inv]
  have hwhole (w : ℂ) (_hw : ‖w‖ < 1) :
      HasProd (fun j => 1 - w / (A j : ℂ)) (barK Y w) := by
    simp only [barK, hy.2.ne, ite_false]
    convert hprod ((r Y : ℂ) * w) using 1
    funext i
    unfold A
    push_cast
    rw [div_div_eq_mul_div, mul_comm w]
  obtain ⟨δ, hδ, _, hδa, hNZ, hU⟩ :=
    locally_uniform_inverse_product (barK Y) A (A 0) 1 (ha 0) zero_lt_one hle hsum hwhole
  have ht (j : ℕ) : Tendsto (fun s : Finset ℕ => WP.realCoeff (finiteInverse A s) j) atTop
      (𝓝 (theta Y j)) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (coefficients_tendsto_inverse (barK Y) (barK_differentiable Y)
        (by rw [barK_zero Y hy]; exact one_ne_zero) A ha δ hδ hδa hNZ hU j)
  have hge (j) : 1 ≤ A j := by
    have h0 : A 0 = 1 := by unfold A; rw [hf, div_self hr.ne']
    exact h0.ge.trans (hle j)
  have hrow (j) : Tendsto (fun s : Finset ℕ =>
      poleRow (WP.realCoeff (finiteInverse A s)) W j) atTop (𝓝 (poleRow (theta Y) W j)) := by
    unfold poleRow
    exact tendsto_finsetSum _ (fun i _ => (ht i).mul tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds.mul (hrow (n + 2))).mul (hrow n))
    (tendsto_const_nhds.mul ((hrow (n + 1)).pow 2))
    (Eventually.of_forall fun s => window_final (window_finite A hge s hd hn h) hb)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
