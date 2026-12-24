import Papers.WP.Proof.HigherOrder.V5ActualRecursiveGevreyOne

/-! Exact propositional predicates of the existing actual finite objects.
These are conclusions produced below, never extra interface fields or inputs. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

def ActualRecursiveCoefficientSpec (P : PsiTheory) (σ : ℝ)
    (Ω : Set ℂ) (C B : ℝ) (M : ℕ) : Prop :=
  IsOpen Ω ∧ Ω ⊆ mergerKernelDomain ∧
  (∀ Y ∈ Icc (0 : ℝ) y₀, (Y : ℂ) ∈ Ω) ∧
  (∀ j d, 1 ≤ d.length →
    AnalyticOnNhd ℂ
      (fun z => WP.HigherOrder.ComplexCanonical.profileCoefficient P mergerKernelRoot z d j) Ω) ∧
  (∀ j p, 1 ≤ p →
    AnalyticOnNhd ℂ
      (fun z => WP.HigherOrder.ComplexCanonical.cuspCoefficient P mergerKernelRoot z p j) Ω ∧
    AnalyticOnNhd ℂ
      (fun z => WP.HigherOrder.ComplexCanonical.genusCoefficient P mergerKernelRoot z p j) Ω) ∧
  (∀ j d, 1 ≤ d.length → ∀ Y ∈ Icc (0 : ℝ) y₀,
    WP.HigherOrder.ComplexCanonical.profileCoefficient P mergerKernelRoot Y d j =
      (WP.HigherOrder.profileCoefficient P Y d j : ℂ)) ∧
  (∀ j p, 1 ≤ p → ∀ Y ∈ Icc (0 : ℝ) y₀,
    WP.HigherOrder.ComplexCanonical.cuspCoefficient P mergerKernelRoot Y p j =
      (WP.HigherOrder.cuspCoefficient P Y p j : ℂ) ∧
    WP.HigherOrder.ComplexCanonical.genusCoefficient P mergerKernelRoot Y p j =
      (WP.HigherOrder.genusCoefficient P Y p j : ℂ)) ∧
  (∀ j d, 1 ≤ d.length → ∀ z ∈ Ω,
    ‖WP.HigherOrder.ComplexCanonical.profileCoefficient P mergerKernelRoot z d j‖ ≤
      C * B^j * ((d.length + M*j : ℕ) : ℝ)^j * Real.exp (σ * d.sum)) ∧
  (∀ j p, 1 ≤ p → ∀ z ∈ Ω,
    ‖WP.HigherOrder.ComplexCanonical.cuspCoefficient P mergerKernelRoot z p j‖ +
      ‖WP.HigherOrder.ComplexCanonical.genusCoefficient P mergerKernelRoot z p j‖ ≤
      C * B^j * ((p + M*j : ℕ) : ℝ)^j)

/-- Actual finite-genus remainders; this is a proposition, not an assumed producer. -/
def ActualRecursiveRemainderSpec (P : PsiTheory) (σ C B : ℝ) (M : ℕ) : Prop :=
  (∀ g d, 1 ≤ d.length → Stable g d.length →
    ∀ L : ℕ, 1 ≤ L → ∀ Y ∈ Icc (0 : ℝ) y₀,
      |profile P g d Y -
        ∑ j ∈ Finset.range L, profileCoefficient P Y d j / (complexity g d.length : ℝ)^j| ≤
        C * B^L * ((d.length + M*L : ℕ) : ℝ)^L /
          (complexity g d.length : ℝ)^L * Real.exp (σ*d.sum)) ∧
  (∀ g p, 1 ≤ p → Stable g p →
    ∀ L : ℕ, 1 ≤ L → ∀ Y ∈ Icc (0 : ℝ) y₀,
      |cuspCorrection P g p Y -
        ∑ j ∈ Finset.range L, cuspCoefficient P Y p j / (complexity g p : ℝ)^j| +
      |genusCorrection P g p Y -
        ∑ j ∈ Finset.range L, genusCoefficient P Y p j / (complexity g p : ℝ)^j| ≤
        C * B^L * ((p + M*L : ℕ) : ℝ)^L / (complexity g p : ℝ)^L)


theorem selected_actual_recursive_coefficient_spec (P : PsiTheory) (σ : ℝ)
    (hσ : 0 < σ) (hσρ : σ < Real.log mergerKernelRadius) :
    ∃ (Ω : Set ℂ) (C B : ℝ) (M : ℕ), 0 < C ∧ 0 < B ∧ 2 ≤ M ∧
      ActualRecursiveCoefficientSpec P σ Ω C B M := by
  obtain ⟨K, A₀, hΩ, hΩv, hcover, hρ, hK, hA₀, hR, hunit, hraw,
    hR0, hR', hA, hAb, hcoef, hbound, hcrit, hmom, hsmallA, hsmallB, hphysical⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      WP.HigherOrder.ComplexCanonical.common_complex_canonical_inputs))
  obtain ⟨T, hT, hsmall⟩ := hsmallB P
  have hhol := WP.HigherOrder.V5.canonical_holomorphy_from_actual_inputs
    mergerKernelDomain hΩ P mergerKernelRoot mergerKernelRadius K A₀ T
    hρ hK hA₀ hT
    (fun l => (hcoef l).2.1) (fun l => (hcoef l).2.2.1)
    (fun z hz l => (hbound z hz l).2.1) (fun z hz l => (hbound z hz l).2.2)
    hA hAb (fun v d => (hsmallA P v d).1) hsmall
  obtain ⟨C, B, m, hC, hB, hm, hprofile, hscalar⟩ :=
    WP.HigherOrder.V5.canonical_coefficients_gevrey_one_on mergerKernelDomain P
      mergerKernelRoot mergerKernelRadius K A₀ T σ hρ hK hA₀ hT hσ hσρ
      (fun z hz l => (hbound z hz l).2.1)
      (fun z hz l => (hbound z hz l).2.2)
      (fun z hz => (hAb z hz).2) hsmall
  let M : ℕ := max 2 ⌈m⌉₊
  have hmM : m ≤ (M : ℝ) := (Nat.le_ceil m).trans
    (Nat.cast_le.mpr (le_max_right 2 ⌈m⌉₊))
  have hM : 2 ≤ M := le_max_left _ _
  refine ⟨mergerKernelDomain, C, B, M, hC, hB, hM, ?_⟩
  refine ⟨hΩ, subset_rfl, hcover, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j d _hd
    exact (hhol j).1 d
  · intro j p _hp
    exact ⟨(hhol j).2.1 p, (hhol j).2.2 p⟩
  · intro j d _hd Y hY
    exact (hphysical P Y hY j).1 d
  · intro j p _hp Y hY
    exact ⟨(hphysical P Y hY j).2.1 p, (hphysical P Y hY j).2.2 p⟩
  · intro j d _hd z hz
    have hbase : (d.length : ℝ)+m*j ≤ ((d.length+M*j : ℕ) : ℝ) := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hmM (Nat.cast_nonneg j)]
    exact (hprofile j d z hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase j)
        (mul_nonneg hC.le (pow_nonneg hB.le j))) (Real.exp_pos _).le)
  · intro j p hp z hz
    have hbase : (p : ℝ)+m*j ≤ ((p+M*j : ℕ) : ℝ) := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hmM (Nat.cast_nonneg j)]
    exact (hscalar j p hp z hz).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hbase j) (mul_nonneg hC.le (pow_nonneg hB.le j)))


#print axioms selected_actual_recursive_coefficient_spec
end WP.HigherOrder.V5
