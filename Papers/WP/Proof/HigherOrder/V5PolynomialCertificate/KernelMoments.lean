import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.FourCoefficientMajorantDefinitions
import Papers.WP.Proof.HigherOrder.CanonicalNormInduction
import Papers.WP.Proof.HigherOrder.V5CanonicalCoefficientBounds

/-! Exact ordinary kernel and moment components for the unchanged four-series
polynomial certificate. No coefficient supremum or desired bound is input. -/
set_option maxHeartbeats 2000000
noncomputable section
namespace WP.V5.PolynomialCertificate
open Set WP.HigherOrder WP.V5.Task2.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining

theorem kernel_control_on_reference_domain (P : PsiTheory) :
    ∃ C0 Amax : ℝ,
      PolynomialKernelControl P kernelReferenceDomain kernelReferenceRadius C0 Amax := by
  obtain ⟨K, A₀, hΩ, hΩv, hcover, hρ, hK, hA₀, hR, hunit, hraw,
    hR0, hR', hA, hAb, hcoef, hbound, hcrit, hmom, hsmallA, hsmallB, hphysical⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      ComplexCanonical.common_complex_canonical_inputs))
  obtain ⟨T, hT, hsmall⟩ := hsmallB P
  let C0 := max K T
  have hKC : K ≤ C0 := le_max_left _ _
  have hTC : T ≤ C0 := le_max_right _ _
  have hC : 0 < C0 := hK.trans_le hKC
  have hnon : ((fun z => ‖ComplexCanonical.kernelA kernelReferenceRoot z‖) ''
      kernelReferenceDomain).Nonempty := by
    refine ⟨_, 0, ?_, rfl⟩
    exact hcover 0 ⟨le_rfl, y₀_pos.le⟩
  have hmin : A₀⁻¹ ≤ kernelNormInf kernelReferenceDomain := by
    apply le_csInf hnon
    rintro _ ⟨z, hz, rfl⟩
    have hne := (hAb z hz).1
    have hinv := (hAb z hz).2.2
    rw [norm_inv] at hinv
    exact (inv_le_comm₀ hA₀ (norm_pos_iff.mpr hne)).mpr hinv
  refine ⟨C0, A₀, hΩ, hΩv, subset_rfl, hcover, hρ, hC,
    (inv_pos.mpr hA₀).trans_le hmin, hA₀,
    (fun z hz => (hAb z hz).2.1), ?_, ?_, ?_⟩
  · intro z hz l
    exact ((hbound z hz l).2.1).trans
      (div_le_div_of_nonneg_right hKC (pow_nonneg (by linarith) _))
  · intro z hz d _hd
    exact ((hbound z hz d).2.2).trans
      (div_le_div_of_nonneg_right hKC (pow_nonneg (by linarith) _))
  · intro g d hs z hz
    calc
      _ ≤ Real.Gamma (complexity g d.length : ℝ) * T ^ complexity g d.length :=
        hsmall g d hs z hz
      _ ≤ Real.Gamma (complexity g d.length : ℝ) * C0 ^ complexity g d.length :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hTC _)
          (Real.Gamma_nonneg_of_nonneg (by positivity))
      _ = _ := mul_comm _ _

/-- The exact source geometric summand, not a larger unspecified constant. -/
theorem exact_moment_series (ρ : ℝ) (M : ℕ) (_hM : 0 < M)
    (hgap : Real.exp (2/(M : ℝ)) < ρ) :
    Summable (fun n : ℕ => ρ⁻¹^n * Real.exp (2*((n : ℝ)+1)/(M : ℝ))) := by
  have hρ : 0 < ρ := (Real.exp_pos _).trans hgap
  have hratio : |ρ⁻¹ * Real.exp (2/(M : ℝ))| < 1 := by
    rw [abs_of_pos (mul_pos (inv_pos.mpr hρ) (Real.exp_pos _))]
    rw [inv_mul_eq_div]
    exact (div_lt_one hρ).mpr hgap
  have hs := (summable_geometric_of_abs_lt_one hratio).mul_right
    (Real.exp (2/(M : ℝ)))
  convert hs using 1
  ext n
  rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  rw [show 2*((n : ℝ)+1)/(M : ℝ) = (n : ℝ)*(2/(M : ℝ))+2/(M : ℝ) by ring]

theorem exact_polynomial_shift_bound (M j k : ℕ) (hM : 0 < M)
    (hk : k ≤ 2*j) (S : ℝ) (hS : 1 ≤ S) (hMj : (M : ℝ)*j ≤ S) (n : ℕ) :
    (S+(n : ℝ)+1)^k ≤ S^k * Real.exp (2*((n : ℝ)+1)/(M : ℝ)) := by
  have hS0 : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hbase : S+(n : ℝ)+1 = S*(((n : ℝ)+1)/S+1) := by field_simp; ring_nf
  rw [hbase, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hS0.le _)
  calc
    (((n : ℝ)+1)/S+1)^k ≤ (Real.exp (((n : ℝ)+1)/S))^k :=
      pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ = Real.exp ((k : ℝ)*(((n : ℝ)+1)/S)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hks : (k : ℝ)/S ≤ 2/(M : ℝ) := by
        apply (div_le_div_iff₀ hS0 hM0).mpr
        have hkR : (k : ℝ) ≤ 2*j := by exact_mod_cast hk
        nlinarith [mul_le_mul_of_nonneg_left hkR hM0.le]
      have hh := mul_le_mul_of_nonneg_right hks
        (show (0 : ℝ) ≤ (n : ℝ)+1 by positivity)
      convert hh using 1 <;> ring_nf

/-- Exact C1 bound for any full geometric family. -/
theorem exact_geometric_moment_bound (ρ C0 : ℝ) (M j k : ℕ)
    (hρ : 0 < ρ) (hC0 : 0 ≤ C0) (hM : 0 < M)
    (hgap : Real.exp (2/(M : ℝ)) < ρ) (hk : k ≤ 2*j)
    (S : ℝ) (hS : 1 ≤ S) (hMj : (M : ℝ)*j ≤ S)
    (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n) (hf : ∀ n, f n ≤ C0/ρ^n) :
    Summable (fun n : ℕ => f n*(S+(n : ℝ)+1)^k) ∧
      (∑' n : ℕ, f n*(S+(n : ℝ)+1)^k) ≤ polynomialMomentConstant ρ C0 M*S^k := by
  have hs := (exact_moment_series ρ M hM hgap).mul_left (C0*S^k)
  have hpoint (n : ℕ) : f n*(S+(n : ℝ)+1)^k ≤
      (C0*S^k)*(ρ⁻¹^n * Real.exp (2*((n : ℝ)+1)/(M : ℝ))) := by
    calc
      _ ≤ (C0/ρ^n)*(S^k*Real.exp (2*((n : ℝ)+1)/(M : ℝ))) :=
        mul_le_mul (hf n) (exact_polynomial_shift_bound M j k hM hk S hS hMj n)
          (by positivity) (by positivity)
      _ = _ := by rw [div_eq_mul_inv, inv_pow]; ring
  have hsf : Summable (fun n : ℕ => f n*(S+(n : ℝ)+1)^k) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hf0 n) (by positivity)) hpoint hs
  refine ⟨hsf, ?_⟩
  calc
    _ ≤ ∑' n : ℕ, (C0*S^k)*(ρ⁻¹^n * Real.exp (2*((n : ℝ)+1)/(M : ℝ))) :=
      hsf.tsum_le_tsum hpoint hs
    _ = _ := by rw [tsum_mul_left]; unfold polynomialMomentConstant; ring

theorem moment_scale_exists (ρ lower : ℝ) (hρ : 1 < ρ) :
    ∃ M : ℕ, 2 ≤ M ∧ lower ≤ (M : ℝ) ∧ Real.exp (2/(M : ℝ)) < ρ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max lower (2/Real.log ρ))
  let M := max 2 N
  have hNM : (N : ℝ) ≤ M := by exact_mod_cast (le_max_right 2 N)
  have hM : (0 : ℝ) < M := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast (le_max_left 2 N)
    linarith
  have hlog : 0 < Real.log ρ := Real.log_pos hρ
  have hlower := (le_max_left lower (2/Real.log ρ)).trans hN.le |>.trans hNM
  have hlarge : 2/Real.log ρ < (M : ℝ) :=
    (lt_of_le_of_lt (le_max_right _ _) hN).trans_le hNM
  refine ⟨M, le_max_left _ _, hlower, ?_⟩
  calc
    Real.exp (2/(M : ℝ)) < Real.exp (Real.log ρ) := by
      apply Real.exp_lt_exp.mpr
      apply (div_lt_iff₀ hM).mpr
      have h := (div_lt_iff₀ hlog).mp hlarge
      nlinarith
    _ = ρ := Real.exp_log (by linarith)

theorem moment_constant_pos (ρ C0 : ℝ) (M : ℕ) (hρ : 0 < ρ)
    (hC0 : 0 < C0) (hM : 0 < M) (hgap : Real.exp (2/(M : ℝ)) < ρ) :
    0 < polynomialMomentConstant ρ C0 M := by
  apply mul_pos hC0
  have h := (exact_moment_series ρ M hM hgap).le_tsum 0
    (fun n _ => mul_nonneg (pow_nonneg (inv_pos.mpr hρ).le _) (Real.exp_pos _).le)
  exact lt_of_lt_of_le (by positivity) h

/-- Both source moment clauses, with the literal d+1 dilaton indexing. -/
theorem moment_control_of_kernel (P : PsiTheory) (Ω : Set ℂ) (ρ C0 Amax : ℝ)
    (hkernel : PolynomialKernelControl P Ω ρ C0 Amax)
    (M : ℕ) (hM : 0 < M) (hgap : Real.exp (2/(M : ℝ)) < ρ) :
    PolynomialMomentControl Ω M (polynomialMomentConstant ρ C0 M) := by
  rcases hkernel with ⟨_hopen, _hconvex, _hsub, _hcover, hρ, hC0, _hinf,
    _hAmax, _hA, hw, hd, _hsmall⟩
  intro z hz j k hk S hS hMj
  have hweight := exact_geometric_moment_bound ρ C0 M j k (by linarith) hC0.le hM
    hgap hk S hS hMj
    (fun n => ‖WP.Analysis.complexWeightCoeff kernelReferenceRoot n z‖)
    (fun n => norm_nonneg _) (hw z hz)
  let f : ℕ → ℝ := fun n => if n=0 then 0 else
    ‖WP.Analysis.complexDilatonCoefficient kernelReferenceRoot n z‖
  have hf0 : ∀ n, 0 ≤ f n := by intro n; dsimp [f]; split_ifs <;> positivity
  have hf : ∀ n, f n ≤ C0/ρ^n := by
    intro n
    by_cases hn : n=0
    · simp only [f, ite_eq_left hn]; positivity
    · simp only [f, ite_eq_right hn]
      exact hd z hz n (by omega)
  have hdilaton := exact_geometric_moment_bound ρ C0 M j k (by linarith) hC0.le hM
    hgap hk S hS hMj f hf0 hf
  have hshift : Summable (fun d : ℕ =>
      ‖WP.Analysis.complexDilatonCoefficient kernelReferenceRoot (d+1) z‖ *
        (S+((d+1 : ℕ) : ℝ)+1)^k) := by
    simpa only [f, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false] using
      (summable_nat_add_iff 1).mpr hdilaton.1
  have hsum : (∑' d : ℕ,
      ‖WP.Analysis.complexDilatonCoefficient kernelReferenceRoot (d+1) z‖ *
        (S+((d+1 : ℕ) : ℝ)+1)^k) = ∑' n : ℕ, f n*(S+(n : ℝ)+1)^k := by
    rw [hdilaton.1.tsum_eq_zero_add]
    simp only [f, ite_eq_left rfl, zero_mul, zero_add, Nat.add_eq_zero_iff,
      Nat.one_ne_zero, and_false, ite_false]
  exact ⟨hweight.1, hshift, hweight.2, hsum ▸ hdilaton.2⟩

/-- The actual complete kernel/moment prefix of the certificate, on the full
already selected reference domain, allowing any required lower order scale. -/
theorem kernel_moment_prefix (P : PsiTheory) (lower : ℝ) :
    ∃ C0 Amax : ℝ, ∃ M : ℕ,
      PolynomialKernelControl P kernelReferenceDomain kernelReferenceRadius C0 Amax ∧
      2 ≤ M ∧ lower ≤ (M : ℝ) ∧ Real.exp (2/(M : ℝ)) < kernelReferenceRadius ∧
      Summable (fun n : ℕ => kernelReferenceRadius⁻¹^n *
        Real.exp (2*((n : ℝ)+1)/(M : ℝ))) ∧
      0 < polynomialMomentConstant kernelReferenceRadius C0 M ∧
      PolynomialMomentControl kernelReferenceDomain M
        (polynomialMomentConstant kernelReferenceRadius C0 M) := by
  obtain ⟨C0, Amax, hk⟩ := kernel_control_on_reference_domain P
  obtain ⟨M, hM, hlower, hgap⟩ := moment_scale_exists _ lower hk.2.2.2.2.1
  have hM0 : 0 < M := by omega
  have hρ : 0 < kernelReferenceRadius := by linarith [hk.2.2.2.2.1]
  exact ⟨C0, Amax, M, hk, hM, hlower, hgap, exact_moment_series _ M hM0 hgap,
    moment_constant_pos _ _ M hρ hk.2.2.2.2.2.1 hM0 hgap,
    moment_control_of_kernel P _ _ _ _ hk M hM0 hgap⟩

end WP.V5.PolynomialCertificate
