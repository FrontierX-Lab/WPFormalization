import Papers.WP.Proof.Geometry.HyperbolicNormalizer

noncomputable section
open scoped MatrixGroups UpperHalfPlane Topology
open Set Filter

namespace WP.Geometry.HyperbolicThin
open HyperbolicModel HyperbolicModel.Axial AxisClassification
open HyperbolicCollar

/-- An actual upper triangular element conjugates actual unipotents by its
squared lower diagonal entry. Its upper entry cancels; no diagonalization is assumed. -/
theorem upper_inverse_conjugate_unipotent (A : SL(2, ℝ)) (hc : A 1 0=0) (s : ℝ) :
    A⁻¹*unipotent s*A=unipotent ((A 1 1)^2*s) := by
  have hd := A.property
  rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hd
  apply Subtype.ext
  change Matrix.adjugate A.val*(unipotent s).val*A.val = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, unipotent, hc]
  all_goals nlinarith

/-- A real contracting upper-triangular normalizer cannot coexist with a
nonzero unipotent in the same actual discrete subgroup. -/
theorem unipotent_zero_of_contracting_upper (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] (A : SL(2, ℝ)) (hA : A ∈ Γ) (hc : A 1 0=0)
    (hq0 : 0 < (A 1 1)^2) (hq1 : (A 1 1)^2 < 1)
    (s : ℝ) (hs : unipotent s ∈ Γ) : s=0 := by
  let q := (A 1 1)^2
  have hmem (n : ℕ) : unipotent (q^n*s) ∈ Γ := by
    induction n with
    | zero => simpa using hs
    | succ n hn =>
      have h := Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hA) hn) hA
      rw [upper_inverse_conjugate_unipotent A hc] at h
      simpa only [q, pow_succ, mul_assoc, mul_comm, mul_left_comm] using h
  let f (n : ℕ) : Γ := ⟨unipotent (q^n*s), hmem n⟩
  have hp : Tendsto (fun n : ℕ => q^n*s) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const s
  have hf : Tendsto f atTop (𝓝 (1 : Γ)) := by
    apply tendsto_subtype_rng.mpr
    have h := unipotent_continuous.continuousAt.tendsto.comp hp
    simpa [f, Function.comp_def] using h
  have he : ∀ᶠ n in atTop, f n=1 := by
    have hmem : ({1} : Set Γ) ∈ 𝓝 (1 : Γ) := by simp [nhds_discrete]
    exact hf hmem
  obtain ⟨n,hn⟩ := he.exists
  have h := congrArg (fun B : Γ => (B : SL(2, ℝ)) 0 1) hn
  change q^n*s=0 at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hq0.ne')

/-- Both positive and negative hyperbolic upper-triangular elements are
covered, choosing the contracting direction inside the actual group. -/
theorem unipotent_zero_of_upper_hyperbolic (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] (A : SL(2, ℝ)) (hA : A ∈ Γ) (hc : A 1 0=0)
    (hhyper : 2 < |Matrix.trace A.val|) (s : ℝ) (hs : unipotent s ∈ Γ) : s=0 := by
  have hd := A.property
  rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hd
  have ha0 : A 0 0 ≠ 0 := by intro h; rw [h, zero_mul] at hd; norm_num at hd
  have hd0 : A 1 1 ≠ 0 := by intro h; rw [h, mul_zero] at hd; norm_num at hd
  by_cases hsmall : (A 1 1)^2 < 1
  · exact unipotent_zero_of_contracting_upper Γ A hA hc (sq_pos_of_ne_zero hd0) hsmall s hs
  · have hlarge : 1 < (A 1 1)^2 := by
      have hne : (A 1 1)^2 ≠ 1 := by
        intro he
        have hea : A 0 0=A 1 1 := by
          have h : A 0 0*(A 1 1)^2=A 1 1 := by
            calc
              _ = (A 0 0*A 1 1)*A 1 1 := by ring
              _ = _ := by rw [hd, one_mul]
          simpa only [he, mul_one] using h
        rw [Matrix.trace_fin_two, hea] at hhyper
        nlinarith [sq_abs (A 1 1+A 1 1)]
      exact lt_of_le_of_ne (le_of_not_gt hsmall) hne.symm
    have haSmall : (A 0 0)^2 < 1 := by
      have h := congrArg (fun x : ℝ => x^2) hd
      nlinarith [sq_nonneg (A 0 0)]
    have hInvc : A⁻¹ 1 0=0 := by
      change Matrix.adjugate A.val 1 0=0
      norm_num [Matrix.adjugate_fin_two, hc]
    have hInvd : A⁻¹ 1 1=A 0 0 := by
      change Matrix.adjugate A.val 1 1=A 0 0
      norm_num [Matrix.adjugate_fin_two]
    apply unipotent_zero_of_contracting_upper Γ A⁻¹ (Γ.inv_mem hA) hInvc _ _ s hs
    · rw [hInvd]
      exact sq_pos_of_ne_zero ha0
    · rwa [hInvd]

end WP.Geometry.HyperbolicThin
