import Papers.WP.Proof.Geometry.QuadraticContraction
import Papers.WP.Proof.Geometry.HyperbolicAxisClassification

/-! Shimizu's lower-left entry bound with both signs of the unit parabolic.
The actual discrete group contains the conjugation iterates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Geometry.HyperbolicCusps

open Set Filter HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis
open scoped MatrixGroups Topology

/-- Matrix entries of one conjugate of the signed unit unipotent. -/
theorem signed_unit_conjugate_entries (A B : SL(2, ℝ)) (σ : ℝ)
    (hA₀ : A 0 0 = σ) (hA₁ : A 0 1 = σ) (hA₂ : A 1 0 = 0) (hA₃ : A 1 1 = σ) :
    (B * A * B⁻¹) 0 0 = σ * (1 - B 0 0 * B 1 0) ∧
    (B * A * B⁻¹) 0 1 = σ * (B 0 0) ^ 2 ∧
    (B * A * B⁻¹) 1 0 = -σ * (B 1 0) ^ 2 ∧
    (B * A * B⁻¹) 1 1 = σ * (1 + B 0 0 * B 1 0) := by
  have hdet := B.property
  rw [Matrix.det_fin_two] at hdet
  change (B.val * A.val * Matrix.adjugate B.val) 0 0 = _ ∧
    (B.val * A.val * Matrix.adjugate B.val) 0 1 = _ ∧
    (B.val * A.val * Matrix.adjugate B.val) 1 0 = _ ∧
    (B.val * A.val * Matrix.adjugate B.val) 1 1 = _
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, hA₀, hA₁, hA₂, hA₃]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [congrArg (fun x : ℝ => σ * x) hdet]
  · ring
  · ring
  · nlinarith [congrArg (fun x : ℝ => σ * x) hdet]

theorem signed_unit_entries (A : SL(2, ℝ))
    (hA : A = unipotent 1 ∨ A = -unipotent 1) :
    |A 0 0| = 1 ∧ A 0 1 = A 0 0 ∧ A 1 0 = 0 ∧ A 1 1 = A 0 0 := by
  rcases hA with rfl | rfl <;> norm_num [unipotent]

/-- The exact unit-width precisely-invariant horoball threshold in a
discrete actual matrix group. No torsion-free hypothesis is needed. -/
theorem signed_unit_shimizu (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (A B : SL(2, ℝ)) (hA : A ∈ Γ) (hB : B ∈ Γ)
    (hAForm : A = unipotent 1 ∨ A = -unipotent 1) :
    B 1 0 = 0 ∨ 1 ≤ |B 1 0| := by
  by_contra! h
  obtain ⟨hBne, hsmall⟩ := h
  obtain ⟨hσ, he₁, he₂, he₃⟩ := signed_unit_entries A hAForm
  let σ := A 0 0
  let C := conjugateIterate A B
  let c (n : ℕ) := C n 1 0
  let a (n : ℕ) := C n 0 0
  let ρ := |B 1 0|
  have hρ₀ : 0 ≤ ρ := abs_nonneg _
  have hρ₁ : ρ < 1 := hsmall
  have hσ₁ : |σ| = 1 := hσ
  have hEntry (n : ℕ) :
      a (n + 1) = σ * (1 - a n * c n) ∧
      C (n + 1) 0 1 = σ * (a n) ^ 2 ∧
      c (n + 1) = -σ * (c n) ^ 2 ∧
      C (n + 1) 1 1 = σ * (1 + a n * c n) :=
    signed_unit_conjugate_entries A (C n) σ rfl he₁ he₂ he₃
  have hcAbs (n : ℕ) : |c (n + 1)| = |c n| ^ 2 := by
    rw [(hEntry n).2.2.1, abs_mul, abs_neg, hσ₁, abs_pow, one_mul]
  have hcBound (n : ℕ) : |c n| ≤ ρ := by
    induction n with
    | zero => exact le_rfl
    | succ n hn =>
      rw [hcAbs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hn 2).trans (by nlinarith)
  have hcNonzero (n : ℕ) : c n ≠ 0 := by
    induction n with
    | zero => exact hBne
    | succ n hn =>
      have hσne : σ ≠ 0 := by intro hzero; rw [hzero, abs_zero] at hσ₁; norm_num at hσ₁
      rw [(hEntry n).2.2.1]
      exact mul_ne_zero (neg_ne_zero.mpr hσne) (pow_ne_zero _ hn)
  have hcLim : Tendsto c atTop (𝓝 0) := by
    apply linear_contraction_tendsto_zero c ρ hρ₀ hρ₁
    intro n
    rw [hcAbs, sq]
    exact mul_le_mul_of_nonneg_right (hcBound n) (abs_nonneg _)
  let M := max |a 0| (1 / (1 - ρ))
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have hM₁ : 1 + M * ρ ≤ M := by
    have hm : 1 ≤ M * (1 - ρ) := (div_le_iff₀ (by linarith : 0 < 1 - ρ)).mp (le_max_right _ _)
    linarith
  have haB (n : ℕ) : |a n| ≤ M := by
    induction n with
    | zero => exact le_max_left _ _
    | succ n hn =>
      rw [(hEntry n).1, abs_mul, hσ₁, one_mul]
      calc
        _ ≤ 1 + |a n| * |c n| := by
          simpa only [← sub_eq_add_neg, abs_one, abs_neg, abs_mul] using abs_add_le (1 : ℝ) (-(a n * c n))
        _ ≤ 1 + M * ρ := add_le_add_right (mul_le_mul hn (hcBound n) (abs_nonneg _) hM₀) _
        _ ≤ M := hM₁
  have hp : Tendsto (fun n => a n * c n) atTop (𝓝 0) := by
    have hBound (n : ℕ) : ‖a n * c n‖ ≤ M * |c n| := by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (haB n) (abs_nonneg _)
    refine squeeze_zero_norm hBound ?_
    simpa only [Real.norm_eq_abs, abs_zero, mul_zero] using hcLim.norm.const_mul M
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have haLim : Tendsto a atTop (𝓝 σ) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    have hh : Tendsto (fun n => σ * (1 - a n * c n)) atTop (𝓝 σ) := by
      simpa only [sub_zero, mul_one] using (hOne.sub hp).const_mul σ
    exact hh.congr' (Eventually.of_forall (fun n => (hEntry n).1.symm))
  have hσsq : σ ^ 2 = 1 := by rw [← sq_abs, hσ₁, one_pow]
  have h01 : Tendsto (fun n => C n 0 1) atTop (𝓝 (A 0 1)) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    have hh : Tendsto (fun n => σ * a n ^ 2) atTop (𝓝 (A 0 1)) := by
      simpa only [hσsq, mul_one, he₁] using (haLim.pow 2).const_mul σ
    exact hh.congr' (Eventually.of_forall fun n => (hEntry n).2.1.symm)
  have h11 : Tendsto (fun n => C n 1 1) atTop (𝓝 (A 1 1)) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    have hh : Tendsto (fun n => σ * (1 + a n * c n)) atTop (𝓝 (A 1 1)) := by
      simpa only [add_zero, mul_one, he₃] using (hOne.add hp).const_mul σ
    exact hh.congr' (Eventually.of_forall fun n => (hEntry n).2.2.2.symm)
  have hLim : Tendsto C atTop (𝓝 A) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases i <;> fin_cases j
    · exact haLim
    · exact h01
    · change Tendsto c atTop (𝓝 (A 1 0))
      rwa [he₂]
    · exact h11
  let CΓ (n : ℕ) : Γ := ⟨C n, conjugateIterate_mem Γ A B hA hB n⟩
  have hLimΓ : Tendsto CΓ atTop (𝓝 (⟨A, hA⟩ : Γ)) := tendsto_subtype_rng.mpr hLim
  have hevent : ∀ᶠ n in atTop, CΓ n = ⟨A, hA⟩ := by
    have hmem : ({⟨A, hA⟩} : Set Γ) ∈ 𝓝 (⟨A, hA⟩ : Γ) := by simp [nhds_discrete]
    exact hLimΓ hmem
  obtain ⟨n, hn⟩ := hevent.exists
  exact hcNonzero n ((congrArg (fun g : Γ => (g : SL(2, ℝ)) 1 0) hn).trans he₂)

end WP.Geometry.HyperbolicCusps
