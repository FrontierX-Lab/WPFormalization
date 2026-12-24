import Papers.WP.Proof.Geometry.SmallDiagonalConvergence

noncomputable section
open scoped MatrixGroups UpperHalfPlane Topology
open Set Filter

namespace WP.Geometry.HyperbolicMargulis

/-- The actual free SL action excludes every trace-zero matrix. -/
theorem trace_ne_zero_of_free (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (B : SL(2, ℝ)) (hB : B ∈ Γ) : Matrix.trace B.val ≠ 0 := by
  intro ht
  have hd : B 1 1 = - B 0 0 := by
    rw [Matrix.trace_fin_two] at ht
    linarith
  have hdet := B.property
  rw [Matrix.det_fin_two, hd] at hdet
  have hsq : B * B = -(1 : SL(2, ℝ)) := by
    apply Subtype.ext
    change B.val * B.val = -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, hd]
    all_goals nlinarith
  let β : Γ := ⟨B, hB⟩
  have hfix : (β * β) • UpperHalfPlane.I = UpperHalfPlane.I := by
    change (B * B) • UpperHalfPlane.I = _
    rw [hsq]
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    norm_num [UpperHalfPlane.num, UpperHalfPlane.denom, Algebra.algebraMap_self_apply]
  have he : β * β = 1 := IsCancelSMul.eq_one_of_smul hfix
  have hmat : B * B = 1 := congrArg (fun b : Γ => (b : SL(2, ℝ))) he
  have hc := congrArg (fun b : SL(2, ℝ) => b 0 0) (hsq.symm.trans hmat)
  norm_num at hc

/-- The discrete small-conjugation argument only needs nonzero trace
for each backward step. This includes groups containing a central sign. -/
theorem diagonal_of_small_conjugacy_of_trace_ne_zero (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] (hTrace : ∀ C ∈ Γ, Matrix.trace C.val ≠ 0)
    (A B : SL(2, ℝ))
    (hA : A ∈ Γ) (hB : B ∈ Γ) (hb : A 0 1 = 0) (hc : A 1 0 = 0)
    (hdiff : A 0 0 ≠ A 1 1)
    (hq : (A 0 0 - A 1 1)^2 * (1 + |B 0 1 * B 1 0|) < 1)
    (hr : max |A 0 0| |A 1 1| * |A 0 0 - A 1 1| +
      |B 0 1 * B 1 0| * (A 0 0 - A 1 1)^2 < 1) :
    B 0 1 = 0 ∧ B 1 0 = 0 := by
  let C (n : ℕ) : Γ := ⟨conjugateIterate A B n, conjugateIterate_mem Γ A B hA hB n⟩
  have ht : Tendsto C atTop (𝓝 (⟨A, hA⟩ : Γ)) :=
    tendsto_subtype_rng.mpr (conjugateIterate_tendsto_of_small A B hb hc hq hr)
  have he : ∀ᶠ n in atTop, C n = ⟨A, hA⟩ := by
    have hmem : ({⟨A, hA⟩} : Set Γ) ∈ 𝓝 (⟨A, hA⟩ : Γ) := by simp [nhds_discrete]
    exact ht hmem
  obtain ⟨n, hn⟩ := he.exists
  have hback (n : ℕ) :
      conjugateIterate A B n 0 1 = 0 → conjugateIterate A B n 1 0 = 0 →
        B 0 1 = 0 ∧ B 1 0 = 0 := by
    induction n with
    | zero => exact fun h₁ h₂ => ⟨h₁, h₂⟩
    | succ n ih =>
      intro h₁ h₂
      obtain ⟨h₁', h₂'⟩ := diagonal_of_conjugate_diagonal A (conjugateIterate A B n)
        hb hc hdiff (hTrace _ (conjugateIterate_mem Γ A B hA hB n)) h₁ h₂
      exact ih h₁' h₂'
  apply hback n
  · exact (congrArg (fun g : Γ => (g : SL(2, ℝ)) 0 1) hn).trans hb
  · exact (congrArg (fun g : Γ => (g : SL(2, ℝ)) 1 0) hn).trans hc

/-- Discreteness turns the concrete convergent conjugation sequence into an
exact diagonal conclusion. Freeness is used only to exclude the antidiagonal
normalizer, not as a disguised commutativity assumption. -/
theorem diagonal_of_small_conjugacy (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (A B : SL(2, ℝ))
    (hA : A ∈ Γ) (hB : B ∈ Γ) (hb : A 0 1 = 0) (hc : A 1 0 = 0)
    (hdiff : A 0 0 ≠ A 1 1)
    (hq : (A 0 0 - A 1 1)^2 * (1 + |B 0 1 * B 1 0|) < 1)
    (hr : max |A 0 0| |A 1 1| * |A 0 0 - A 1 1| +
      |B 0 1 * B 1 0| * (A 0 0 - A 1 1)^2 < 1) :
    B 0 1 = 0 ∧ B 1 0 = 0 :=
  diagonal_of_small_conjugacy_of_trace_ne_zero Γ (trace_ne_zero_of_free Γ) A B
    hA hB hb hc hdiff hq hr

/-- The small-matrix commutation conclusion with a trace condition. -/
theorem commute_of_small_diagonal_of_trace_ne_zero (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] (hTrace : ∀ C ∈ Γ, Matrix.trace C.val ≠ 0)
    (A B : SL(2, ℝ))
    (hA : A ∈ Γ) (hB : B ∈ Γ) (hb : A 0 1 = 0) (hc : A 1 0 = 0)
    (hdiff : A 0 0 ≠ A 1 1)
    (hq : (A 0 0 - A 1 1)^2 * (1 + |B 0 1 * B 1 0|) < 1)
    (hr : max |A 0 0| |A 1 1| * |A 0 0 - A 1 1| +
      |B 0 1 * B 1 0| * (A 0 0 - A 1 1)^2 < 1) : Commute A B := by
  obtain ⟨hBb, hBc⟩ := diagonal_of_small_conjugacy_of_trace_ne_zero Γ hTrace A B hA hB hb hc hdiff hq hr
  show A * B = B * A
  apply Subtype.ext
  change A.val * B.val = B.val * A.val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hb, hc, hBb, hBc, mul_comm]

/-- The small-matrix conclusion is actual group commutativity. -/
theorem commute_of_small_diagonal (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (A B : SL(2, ℝ))
    (hA : A ∈ Γ) (hB : B ∈ Γ) (hb : A 0 1 = 0) (hc : A 1 0 = 0)
    (hdiff : A 0 0 ≠ A 1 1)
    (hq : (A 0 0 - A 1 1)^2 * (1 + |B 0 1 * B 1 0|) < 1)
    (hr : max |A 0 0| |A 1 1| * |A 0 0 - A 1 1| +
      |B 0 1 * B 1 0| * (A 0 0 - A 1 1)^2 < 1) : Commute A B :=
  commute_of_small_diagonal_of_trace_ne_zero Γ (trace_ne_zero_of_free Γ) A B
    hA hB hb hc hdiff hq hr

end WP.Geometry.HyperbolicMargulis
