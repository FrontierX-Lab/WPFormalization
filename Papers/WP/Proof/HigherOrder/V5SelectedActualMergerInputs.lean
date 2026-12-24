import Papers.WP.Proof.HigherOrder.V5ActualMergerInductionAtom
import Papers.WP.Proof.HigherOrder.V5CanonicalCoefficientBounds

/-! The merger row uses the current selected kernel radius and its already
proved coefficient theorem. No independently selected smaller radius is used. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

/-- Exactly the canonical selected kernel domain, written independently of statement modules. -/
abbrev mergerKernelDomain : Set ℂ :=
  Classical.choose ComplexCanonical.common_complex_canonical_inputs

abbrev mergerKernelRoot : ℂ → ℂ :=
  Classical.choose (Classical.choose_spec ComplexCanonical.common_complex_canonical_inputs)

abbrev mergerKernelRadius : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    ComplexCanonical.common_complex_canonical_inputs))

lemma selected_actual_gevrey_coefficients (P : PsiTheory) (σ : ℝ)
    (hσ : 0 < σ) (hσρ : σ < Real.log mergerKernelRadius) :
    ∃ C B Mc : ℝ, 0 < C ∧ 0 < B ∧ 0 < Mc ∧
      (∀ i : ℕ, ∀ d : List ℕ, 1 ≤ d.length → ∀ Y ∈ Icc (0 : ℝ) y₀,
        |profileCoefficient P Y d i| ≤ C * B ^ i * (d.length + Mc * i) ^ i * Real.exp (σ * d.sum)) ∧
      (∀ i p : ℕ, 1 ≤ p → ∀ Y ∈ Icc (0 : ℝ) y₀,
        |cuspCoefficient P Y p i| + |genusCoefficient P Y p i| ≤ C * B ^ i * (p + Mc * i) ^ i) := by
  obtain ⟨K, A₀, _hΩ, _hΩv, hcover, hρ, hK, hA₀, _hR, _hunit, _hraw,
    _hR0, _hR', _hA, hAb, _hcoef, hbound, _hcrit, _hmom, _hsmallA, hsmallB, hphysical⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      ComplexCanonical.common_complex_canonical_inputs))
  obtain ⟨T, hT, hsmall⟩ := hsmallB P
  obtain ⟨C, B, Mc, hC, hB, hMc, hp, hs⟩ :=
    canonical_coefficients_gevrey_one_on mergerKernelDomain P mergerKernelRoot
      mergerKernelRadius K A₀ T σ hρ hK hA₀ hT hσ hσρ
      (fun z hz l => (hbound z hz l).2.1)
      (fun z hz l => (hbound z hz l).2.2)
      (fun z hz => (hAb z hz).2) hsmall
  refine ⟨C, B, Mc, hC, hB, hMc, ?_, ?_⟩
  · intro i d _hd Y hY
    have hb := hp i d (Y : ℂ) (hcover Y hY)
    have htrace : ComplexCanonical.profileCoefficient P mergerKernelRoot (Y : ℂ) d i =
        (profileCoefficient P Y d i : ℂ) := (hphysical P Y hY i).1 d
    rw [htrace, Complex.norm_real, Real.norm_eq_abs] at hb
    exact hb
  · intro i p hp Y hY
    have hb := hs i p hp (Y : ℂ) (hcover Y hY)
    have htc : ComplexCanonical.cuspCoefficient P mergerKernelRoot (Y : ℂ) p i =
        (cuspCoefficient P Y p i : ℂ) := (hphysical P Y hY i).2.1 p
    have htg : ComplexCanonical.genusCoefficient P mergerKernelRoot (Y : ℂ) p i =
        (genusCoefficient P Y p i : ℂ) := (hphysical P Y hY i).2.2 p
    rw [htc, htg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hb
    exact hb

lemma selected_actual_kernel_geometric_bounds :
    ∃ K A₀ : ℝ, 1 < mergerKernelRadius ∧ 0 < K ∧ 0 < A₀ ∧
      (∀ Y ∈ Icc (0 : ℝ) y₀, ∀ l : ℕ, |weight Y l| ≤ K / mergerKernelRadius ^ l) ∧
      (∀ Y ∈ Icc (0 : ℝ) y₀, |WP.A Y| ≤ A₀) := by
  obtain ⟨K, A₀, hΩ, _hΩv, hcover, hρ, hK, hA₀, hR, hunit, hraw,
    hR0, _hR', _hA, hAb, _hcoef, hbound, _hcrit, _hmom, _hsmallA, _hsmallB, _hphysical⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      ComplexCanonical.common_complex_canonical_inputs))
  refine ⟨K, A₀, hρ, hK, hA₀, ?_, ?_⟩
  · intro Y hY l
    have hphys := ComplexCanonical.actual_kernel_inputs_restrict_closed
      mergerKernelDomain hΩ hcover mergerKernelRoot hR hR0 hraw
      (fun z hz => (hunit z hz).1) Y hY
    have hb := (hbound (Y : ℂ) (hcover Y hY) l).2.1
    change ‖WP.Analysis.complexWeightCoeff mergerKernelRoot l (Y : ℂ)‖ ≤ K / mergerKernelRadius ^ l at hb
    rw [hphys.2.1 l, Complex.norm_real, Real.norm_eq_abs] at hb
    exact hb
  · intro Y hY
    have hphys := ComplexCanonical.actual_kernel_inputs_restrict_closed
      mergerKernelDomain hΩ hcover mergerKernelRoot hR hR0 hraw
      (fun z hz => (hunit z hz).1) Y hY
    have hb := (hAb (Y : ℂ) (hcover Y hY)).2.1
    change ‖ComplexCanonical.kernelA mergerKernelRoot (Y : ℂ)‖ ≤ A₀ at hb
    rw [hphys.1, Complex.norm_real, Real.norm_eq_abs] at hb
    exact hb

/-- The generic atom consumes the independently proved C1 coefficient clauses;
the public row below supplies them internally at the selected kernel radius. -/
lemma actual_merger_atom_from_known_coefficients
    (P : PsiTheory) (C B Mc σ₀ : ℝ) (hC : 0 < C) (hB : 0 < B) (hMc : 0 < Mc) (hσ₀ : 0 < σ₀)
    (hprof : ∀ i : ℕ, ∀ d : List ℕ, 1 ≤ d.length → ∀ Y ∈ Icc (0 : ℝ) y₀,
      |profileCoefficient P Y d i| ≤ C * B ^ i * (d.length + Mc * i) ^ i * Real.exp (σ₀ * d.sum))
    (hscalar : ∀ i p : ℕ, 1 ≤ p → ∀ Y ∈ Icc (0 : ℝ) y₀,
      |cuspCoefficient P Y p i| + |genusCoefficient P Y p i| ≤ C * B ^ i * (p + Mc * i) ^ i)
    (M A σ₁ a : ℝ) (hA : 0 < A) (hAM : 2 * A ≤ M) (hMcM : Mc * A ≤ M)
    (hσσ : σ₀ ≤ σ₁) (ha : 0 < a) (haA : a ≤ A)
    (g p L : ℕ) (hg : 2 ≤ g) (hp : 2 ≤ p) (hL : 2 ≤ L)
    (d : List ℕ) (hd : d.length = p - 1) (κ Y : ℝ)
    (hκ : (L : ℝ) / (complexity g p : ℝ) ≤ κ) (hY : Y ∈ Icc (0 : ℝ) y₀)
    (E : ℕ → ℝ) (hE : ∀ q, 0 ≤ E q)
    (hprev : ∀ q : ℕ, 1 ≤ q → q < L → ∀ s : Fin 4,
      ExponentialRemainderStage P M A σ₁ s q (E q)) :
    let Z := exponentialOrderScale M a p L
    let β := σ₁ + a * (L - 1 : ℕ) / L
    let B' := 2 * max (2 * max B 1) 1
    |(W P g (p - 1) Y / W P g p Y) * profile P g d Y -
      truncationValue (PowerSeries.C (WP.A Y) * complexityShift 1
        (PowerSeries.X * (formalCusp P Y (p - 1) * formalProfile P Y d))) L
        (1 / (complexity g p : ℝ))| ≤
      |WP.A Y| * Real.exp (2 * κ + 1) * (1 + C + 2 * C ^ 2) * Z ^ (L - 1) /
        (complexity g p : ℝ) ^ L * Real.exp (β * d.sum) *
        (E (L - 1) + (∑ i ∈ Finset.range (L - 1), B' ^ i * E (L - 1 - i)) + B' ^ L) := by
  dsimp only
  have hM : 0 ≤ M := by linarith
  have haM : a ≤ M := by linarith
  have hZ : (L : ℝ) ≤ exponentialOrderScale M a p L := order_le_exponentialOrderScale ha haM
  have hZ0 : 0 ≤ exponentialOrderScale M a p L := exponentialOrderScale_nonneg hM ha _ _
  have hβ : σ₀ ≤ σ₁ + a * (L - 1 : ℕ) / L := by
    have hx : 0 ≤ a * (L - 1 : ℕ) / L := by positivity
    linarith
  have hβ0 : 0 ≤ σ₁ + a * (L - 1 : ℕ) / L := hσ₀.le.trans hβ
  have hED : 1 ≤ Real.exp ((σ₁ + a * (L - 1 : ℕ) / L) * d.sum) :=
    Real.one_le_exp (mul_nonneg hβ0 (Nat.cast_nonneg _))
  obtain ⟨hcusp, hprofile⟩ := merger_child_lower_order_exponential_bounds P M A σ₁ a hM ha haA
    g p L hg hp hL d hd Y hY E hE hprev
  have hknown (i : ℕ) (hi : i ≤ L - 1) :
      ((p - 1 : ℕ) : ℝ) + Mc * i ≤ exponentialOrderScale M a p L :=
    coefficient_scale_le_exponential_parent M Mc A a p L i hMc.le ha haA hMcM (by omega)
  have hcc (i : ℕ) (hi : i ≤ L - 1) :
      |PowerSeries.coeff i (formalCusp P Y (p - 1))| ≤ C * B ^ i * exponentialOrderScale M a p L ^ i := by
    have hs := (le_add_of_nonneg_right (abs_nonneg (genusCoefficient P Y (p - 1) i))).trans
      (hscalar i (p - 1) (by omega) Y hY)
    have hpw := pow_le_pow_left₀ (by positivity : 0 ≤ ((p - 1 : ℕ) : ℝ) + Mc * i) (hknown i hi) i
    simpa only [formalCusp, PowerSeries.coeff_mk] using
      hs.trans (mul_le_mul_of_nonneg_left hpw (by positivity : 0 ≤ C * B ^ i))
  have hcp (i : ℕ) (hi : i ≤ L - 1) :
      |PowerSeries.coeff i (formalProfile P Y d)| ≤ C * B ^ i * exponentialOrderScale M a p L ^ i *
        Real.exp ((σ₁ + a * (L - 1 : ℕ) / L) * d.sum) := by
    have hb := hprof i d (by omega) Y hY
    rw [hd] at hb
    have hpw := pow_le_pow_left₀ (by positivity : 0 ≤ ((p - 1 : ℕ) : ℝ) + Mc * i) (hknown i hi) i
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg d.sum))
    have hterm := mul_le_mul_of_nonneg_left hpw (by positivity : 0 ≤ C * B ^ i)
    have hbase0 : 0 ≤ C * B ^ i * exponentialOrderScale M a p L ^ i := by positivity
    simpa only [formalProfile, PowerSeries.coeff_mk] using hb.trans (mul_le_mul hterm he (Real.exp_pos _).le hbase0)
  exact actual_merger_atom_geometric_prefix P g p L hg hp hL d hd
    (exponentialOrderScale M a p L) κ C B
    (Real.exp ((σ₁ + a * (L - 1 : ℕ) / L) * d.sum)) hZ hκ hC hB hED Y hY
    (E (L - 1)) (hE _) E hE hcusp hprofile hcc hcp

#print axioms selected_actual_gevrey_coefficients
#print axioms selected_actual_kernel_geometric_bounds
#print axioms actual_merger_atom_from_known_coefficients
end WP.HigherOrder.V5
