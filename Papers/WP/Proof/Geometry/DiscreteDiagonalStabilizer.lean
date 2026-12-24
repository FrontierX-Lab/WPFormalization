import Papers.WP.Proof.Geometry.CollarEndpointMatrix
import Papers.WP.Proof.Geometry.HyperbolicAxisClassification
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open scoped MatrixGroups UpperHalfPlane Topology
open Set Filter

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel.Axial AxisClassification

theorem unipotent_continuous : Continuous unipotent := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun t : ℝ => (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j)
  fin_cases i <;> fin_cases j <;> dsimp <;> fun_prop

@[simp] theorem unipotent_zero : unipotent 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotent]

theorem diagonal_inverse_conjugate_unipotent (a t : ℝ) :
    (diagonal a)⁻¹ * unipotent t * diagonal a =
      unipotent ((Real.exp (a / 2))⁻¹ ^ 2 * t) := by
  apply Subtype.ext
  change Matrix.adjugate (diagonal a).val * (unipotent t).val * (diagonal a).val = _
  rw [diagonal_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [unipotent, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Real.exp_ne_zero]
  ring

/-- A discrete subgroup containing a positive diagonal hyperbolic element
contains no nontrivial upper unipotent fixing the same ideal endpoint.
Discreteness is used on the actual sequence of conjugate matrices. -/
theorem unipotent_eq_one_of_diagonal_mem (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] (a t : ℝ) (ha : 0 < a)
    (hA : diagonal a ∈ Γ) (hU : unipotent t ∈ Γ) : t = 0 := by
  let q := (Real.exp (a / 2))⁻¹ ^ 2
  have hq0 : 0 < q := sq_pos_of_pos (inv_pos.mpr (Real.exp_pos _))
  have hq1 : q < 1 := by
    have he : 1 < Real.exp (a / 2) := Real.one_lt_exp_iff.mpr (by linarith)
    have hi : (Real.exp (a / 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ he
    have hp := inv_pos.mpr (Real.exp_pos (a / 2))
    dsimp [q]
    nlinarith
  have hmem (n : ℕ) : unipotent (q ^ n * t) ∈ Γ := by
    induction n with
    | zero => simpa using hU
    | succ n hn =>
      have hc := Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hA) hn) hA
      rw [diagonal_inverse_conjugate_unipotent] at hc
      simpa only [q, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hc
  let f (n : ℕ) : Γ := ⟨unipotent (q ^ n * t), hmem n⟩
  have hp : Tendsto (fun n : ℕ => q ^ n * t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const t
  have hf : Tendsto f atTop (𝓝 (1 : Γ)) := by
    apply tendsto_subtype_rng.mpr
    have hu := unipotent_continuous.continuousAt.tendsto.comp hp
    simpa [f, Function.comp_def] using hu
  have he : ∀ᶠ n in atTop, f n = 1 := by
    have hm : ({1} : Set Γ) ∈ 𝓝 (1 : Γ) := by simp [nhds_discrete]
    exact hf hm
  obtain ⟨n, hn⟩ := he.exists
  have he := congrArg (fun B : Γ => (B : SL(2, ℝ)) 0 1) hn
  change q ^ n * t = 0 at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hq0.ne')

theorem diagonal_commutator_upperTriangular (a : ℝ) (B : SL(2, ℝ))
    (hc : B 1 0 = 0) :
    diagonal a * B * (diagonal a)⁻¹ * B⁻¹ =
      unipotent (B 0 0 * B 0 1 * (Real.exp (a / 2) ^ 2 - 1)) := by
  have hdet : B 0 0 * B 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hc, mul_zero, sub_zero] using B.property
  have hb : B 0 0 ≠ 0 := by
    intro hb
    rw [hb, zero_mul] at hdet
    exact zero_ne_one hdet
  have hd : B 1 1 = (B 0 0)⁻¹ := by
    apply (mul_left_cancel₀ hb)
    rw [hdet, mul_inv_cancel₀ hb]
  apply Subtype.ext
  change (diagonal a).val * B.val * Matrix.adjugate (diagonal a).val *
    Matrix.adjugate B.val = _
  rw [diagonal_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [unipotent, Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two,
      hc, hd, Real.exp_ne_zero, hb]
  all_goals field_simp [Real.exp_ne_zero, hb]
  all_goals ring

/-- Actual discreteness rules out a second hyperbolic axis asymptotic to
the diagonal axis: any group element fixing infinity also fixes zero.
The conclusion is the literal vanishing of both off-diagonal entries. -/
theorem upper_entry_zero_of_lower_entry_zero (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] (a : ℝ) (ha : 0 < a) (hA : diagonal a ∈ Γ)
    (B : SL(2, ℝ)) (hB : B ∈ Γ) (hc : B 1 0 = 0) : B 0 1 = 0 := by
  have hm := Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hA hB) (Γ.inv_mem hA)) (Γ.inv_mem hB)
  rw [diagonal_commutator_upperTriangular a B hc] at hm
  have hz := unipotent_eq_one_of_diagonal_mem Γ a _ ha hA hm
  have hdet : B 0 0 * B 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hc, mul_zero, sub_zero] using B.property
  have hb : B 0 0 ≠ 0 := by
    intro hb
    rw [hb, zero_mul] at hdet
    exact zero_ne_one hdet
  have he : Real.exp (a / 2) ^ 2 - 1 ≠ 0 := by
    have he := Real.one_lt_exp_iff.mpr (show 0 < a / 2 by linarith)
    nlinarith
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right he)).resolve_left hb

theorem diagonal_add (a b : ℝ) : diagonal (a + b) = diagonal a * diagonal b := by
  apply Subtype.ext
  change (diagonal (a + b)).val = (diagonal a).val * (diagonal b).val
  rw [diagonal_val, diagonal_val, diagonal_val]
  have hab : (a + b) / 2 = a / 2 + b / 2 := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hab, Real.exp_add, mul_comm]

theorem diagonal_inv (a : ℝ) : (diagonal a)⁻¹ = diagonal (-a) := by
  apply Subtype.ext
  change Matrix.adjugate (diagonal a).val = (diagonal (-a)).val
  rw [diagonal_val, diagonal_val]
  simp [Matrix.adjugate_fin_two, neg_div, Real.exp_neg]

/-- The stabilizer statement also covers negative traces. Squaring removes
the central sign inside the actual subgroup; no membership of `-1` is assumed. -/
theorem upper_entry_zero_of_signed_diagonal_mem (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] (a : ℝ) (ha : a ≠ 0)
    (hA : diagonal a ∈ Γ ∨ -diagonal a ∈ Γ)
    (B : SL(2, ℝ)) (hB : B ∈ Γ) (hc : B 1 0 = 0) : B 0 1 = 0 := by
  have hAA : diagonal (a + a) ∈ Γ := by
    rw [diagonal_add]
    rcases hA with hA | hA
    · exact Γ.mul_mem hA hA
    · simpa only [neg_mul_neg] using Γ.mul_mem hA hA
  rcases lt_or_gt_of_ne ha with ha | ha
  · have hm := Γ.inv_mem hAA
    rw [diagonal_inv] at hm
    exact upper_entry_zero_of_lower_entry_zero Γ (-(a + a)) (by linarith) hm B hB hc
  · exact upper_entry_zero_of_lower_entry_zero Γ (a + a) (by linarith) hAA B hB hc

end WP.Geometry.HyperbolicCollar
