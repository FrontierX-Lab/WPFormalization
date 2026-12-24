import Papers.WP.Proof.HigherOrder.V5PolynomialCertificate.ActualPrefix

/-! The exact source descent constant exp(12/M). The finite lower-coefficient
assumptions of the operator lemma are ordinary induction hypotheses, not
assumptions of the actual certificate producer. -/
set_option maxHeartbeats 2000000
noncomputable section
namespace WP.V5.PolynomialCertificate
open Set WP.HigherOrder WP.V5.Task2.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining
open PowerSeries

theorem formalExp_one : formalExp 1 = PowerSeries.exp ℝ := by
  ext n
  simp only [formalExp, finiteExp, PowerSeries.coeff_mk, map_one, one_mul,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_exp]
  simp_rw [ite_div, zero_div]
  simp

theorem descendGenus_exact_source_bound (M : ℕ) (hM : 1 ≤ M) (j : ℕ)
    (cusps : ℕ → ComplexCanonical.Series) (next : ComplexCanonical.Series)
    (η γ : WP.HigherOrder.Series)
    (hη : ∀ n, 0 ≤ PowerSeries.coeff n η) (hγ : ∀ n, 0 ≤ PowerSeries.coeff n γ)
    (hγ0 : PowerSeries.constantCoeff γ = 1)
    (hc0 : PowerSeries.constantCoeff (cusps 1) = 1)
    (hn : ∀ i : ℕ, i ≤ j → ‖PowerSeries.coeff i next‖ ≤
      (scalarOrderWeight (M : ℝ) i 2)^(2*i)*PowerSeries.coeff i η)
    (hc1 : ∀ i : ℕ, i ≤ j → ‖PowerSeries.coeff i (cusps 1)‖ ≤
      (scalarOrderWeight (M : ℝ) i 1)^(2*i)*PowerSeries.coeff i γ)
    (hc3 : ∀ i : ℕ, i ≤ j → ‖PowerSeries.coeff i (cusps 3)‖ ≤
      (scalarOrderWeight (M : ℝ) i 3)^(2*i)*PowerSeries.coeff i γ) :
    ‖PowerSeries.coeff j (ComplexCanonical.descendGenus cusps next 1)‖ ≤
      Real.exp (12/(M : ℝ))*(scalarOrderWeight (M : ℝ) j 1)^(2*j)*
        PowerSeries.coeff j (formalExp 1*η*γ*(2-γ)⁻¹) := by
  let S : ℝ := scalarOrderWeight (M : ℝ) j 1+2
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMp : (0 : ℝ) < M := by linarith
  have hSJ : ((j+1 : ℕ) : ℝ) ≤ S := by
    have hm := mul_le_mul_of_nonneg_right hM1 (Nat.cast_nonneg (α:=ℝ) j)
    dsimp only [S, scalarOrderWeight]
    norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hm ⊢
    linarith
  have hS0 : 0 ≤ S := (Nat.cast_nonneg (j+1)).trans hSJ
  have hW (i p : ℕ) (hi : i ≤ j) (hp : p ≤ 3) :
      scalarOrderWeight (M : ℝ) i p ≤ S := by
    have hm := mul_le_mul_of_nonneg_left (show (i : ℝ) ≤ j by exact_mod_cast hi) hM0
    have hpR : (p : ℝ) ≤ 3 := by exact_mod_cast hp
    dsimp only [S, scalarOrderWeight]
    norm_num only [Nat.cast_one]
    linarith
  have hW0 (i p : ℕ) : 0 ≤ scalarOrderWeight (M : ℝ) i p := by
    unfold scalarOrderWeight
    positivity
  have hnext (i : ℕ) (hi : i ≤ j) : ‖PowerSeries.coeff i next‖ ≤
      S^(2*i)*PowerSeries.coeff i η :=
    (hn i hi).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hW0 i 2) (hW i 2 hi (by omega)) _) (hη i))
  have hcusps1 (i : ℕ) (hi : i ≤ j) : ‖PowerSeries.coeff i (cusps 1)‖ ≤
      S^(2*i)*PowerSeries.coeff i γ :=
    (hc1 i hi).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hW0 i 1) (hW i 1 hi (by omega)) _) (hγ i))
  have hcusps3 (i : ℕ) (hi : i ≤ j) : ‖PowerSeries.coeff i (cusps 3)‖ ≤
      S^(2*i)*PowerSeries.coeff i γ :=
    (hc3 i hi).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hW0 i 3) (hW i 3 hi (by omega)) _) (hγ i))
  have hshift (n : ℕ) (hnj : n ≤ j) :
      ‖PowerSeries.coeff n (ComplexCanonical.complexityShift (-1) next)‖ ≤
      S^(2*n)*PowerSeries.coeff n ((PowerSeries.exp ℝ)*η) := by
    have hs := complex_shift_coeff_exponential_majorant (-1) S next
      (fun i => PowerSeries.coeff i η) n (j+1) (by omega) (by norm_num) hSJ hη
      (fun i hi => by simpa only [mul_comm] using hnext i (hi.trans hnj))
    have hmk : PowerSeries.mk (fun i => PowerSeries.coeff i η) = η := by ext i; simp
    rw [hmk] at hs
    simpa only [ComplexCanonical.complexityShift, ComplexCanonical.shiftVariable] using hs
  have hinverse (n : ℕ) (hnj : n ≤ j) :
      ‖PowerSeries.coeff n ((cusps 1)⁻¹)‖ ≤
      S^(2*n)*PowerSeries.coeff n (ComplexCanonical.inverseUnitMajorant γ) :=
    ComplexCanonical.scaled_coeff_unit_inverse_bound (cusps 1) γ S hS0 hc0 hγ0 hγ n
      (fun i hi => hcusps1 i (hi.trans hnj))
  have hEη := coeff_mul_nonneg exp_coeff_nonneg hη
  have hG := ComplexCanonical.inverseUnitMajorant_nonneg γ hγ0 hγ
  have hprod := scaled_coeff_mul_bound
    (ComplexCanonical.complexityShift (-1) next*cusps 3) ((cusps 1)⁻¹)
    ((PowerSeries.exp ℝ)*η*γ) (ComplexCanonical.inverseUnitMajorant γ) S hS0 j
    (coeff_mul_nonneg hEη hγ) hG (fun n hn =>
      scaled_coeff_mul_bound _ _ ((PowerSeries.exp ℝ)*η) γ S hS0 n hEη hγ
        (fun i hi => hshift i (hi.trans hn)) (fun i hi => hcusps3 i (hi.trans hn))) hinverse
  have hbase : 1 ≤ scalarOrderWeight (M : ℝ) j 1 := by
    unfold scalarOrderWeight
    norm_num only [Nat.cast_one]
    linarith [mul_nonneg hM0 (Nat.cast_nonneg (α:=ℝ) j)]
  have hMj : (M : ℝ)*j ≤ scalarOrderWeight (M : ℝ) j 1 := by
    unfold scalarOrderWeight
    norm_num only [Nat.cast_one]
    linarith
  have hpow4 := exact_polynomial_shift_bound M j (2*j) (by omega) le_rfl
    (scalarOrderWeight (M : ℝ) j 1) hbase hMj 1
  have hpow : S^(2*j) ≤ Real.exp (12/(M : ℝ))*
      (scalarOrderWeight (M : ℝ) j 1)^(2*j) := by
    calc
      _ ≤ (scalarOrderWeight (M : ℝ) j 1)^(2*j)*Real.exp (4/(M : ℝ)) := by
        simpa only [S, Nat.cast_one, add_assoc, show (1 : ℝ)+1=2 by norm_num,
          show (2 : ℝ)*2=4 by norm_num] using hpow4
      _ ≤ (scalarOrderWeight (M : ℝ) j 1)^(2*j)*Real.exp (12/(M : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (by norm_num) hMp.le)) (by positivity)
      _ = _ := mul_comm _ _
  have hpos := coeff_mul_nonneg (coeff_mul_nonneg hEη hγ) hG j
  rw [formalExp_one]
  change ‖PowerSeries.coeff j
    (ComplexCanonical.complexityShift (-1) next*cusps 3*(cusps 1)⁻¹)‖ ≤ _
  exact hprod.trans (mul_le_mul_of_nonneg_right hpow hpos)

theorem actual_descent_coefficient_step (P : PsiTheory) (R : ℂ → ℂ) (z : ℂ)
    (j : ℕ) :
    ComplexCanonical.genusCoefficient P R z 1 (j+1) = PowerSeries.coeff (j+1)
      (ComplexCanonical.descendGenus
        (fun p => (ComplexCanonical.hierarchyJet P R z (j+1)).cusp p)
        ((ComplexCanonical.hierarchyJet P R z (j+1)).genus 2) 1) := by
  simp [ComplexCanonical.genusCoefficient, ComplexCanonical.hierarchyJet,
    ComplexCanonical.nextJet, ComplexCanonical.setCoeff]

/-- The fourth literal FE-maj-G inequality for exact representatives of the
actual suprema. Only the already proved representative and constant clauses
are premises; no coefficient bound or descent result is input. -/
theorem actual_descent_inequality (P : PsiTheory) (Ω : Set ℂ) (M : ℕ) (hM : 1 ≤ M)
    (a : FourSeries) (ha : RepresentsCoefficientSup P Ω M a)
    (hconst : ∀ row, PowerSeries.constantCoeff (a row) = 1) :
    ∀ j : ℕ, 1 ≤ j → PowerSeries.coeff j (a .descent) ≤ PowerSeries.coeff j
      (PowerSeries.C (Real.exp (12/(M : ℝ)))*formalExp 1*a .genus*a .cusp*(2-a .cusp)⁻¹) := by
  have hη : ∀ n, 0 ≤ PowerSeries.coeff n (a .genus) := fun n => (ha .genus n).2.1
  have hγ : ∀ n, 0 ≤ PowerSeries.coeff n (a .cusp) := fun n => (ha .cusp n).2.1
  intro j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let target := formalExp 1*a .genus*a .cusp*(2-a .cusp)⁻¹
  have htpos : 0 ≤ PowerSeries.coeff (k+1) target := by
    dsimp only [target]
    rw [formalExp_one]
    exact coeff_mul_nonneg
      (coeff_mul_nonneg (coeff_mul_nonneg exp_coeff_nonneg hη) hγ)
      (ComplexCanonical.inverseUnitMajorant_nonneg _ (hconst .cusp) hγ) _
  have hbound (z : ℂ) (hz : z ∈ Ω) :
      ‖ComplexCanonical.genusCoefficient P kernelReferenceRoot z 1 (k+1)‖ /
        scalarOrderWeight (M : ℝ) (k+1) 1^(2*(k+1)) ≤
      Real.exp (12/(M : ℝ))*PowerSeries.coeff (k+1) target := by
    have hη' (i : ℕ) (hi : i ≤ k+1) :
        ‖PowerSeries.coeff i ((ComplexCanonical.hierarchyJet P kernelReferenceRoot z (k+1)).genus 2)‖ ≤
        scalarOrderWeight (M : ℝ) i 2^(2*i)*PowerSeries.coeff i (a .genus) := by
      rw [ComplexCanonical.hierarchy_genus_stable P _ z 2 (k+1) i hi]
      exact genus_norm_le_representative P Ω M a ha i 2 (by omega) z hz
    have hc' (p i : ℕ) (hp : 1 ≤ p) (hi : i ≤ k+1) :
        ‖PowerSeries.coeff i ((ComplexCanonical.hierarchyJet P kernelReferenceRoot z (k+1)).cusp p)‖ ≤
        scalarOrderWeight (M : ℝ) i p^(2*i)*PowerSeries.coeff i (a .cusp) := by
      rw [ComplexCanonical.hierarchy_cusp_stable P _ z p (k+1) i hi]
      exact cusp_norm_le_representative P Ω M a ha i p hp z hz
    have hd := descendGenus_exact_source_bound M hM (k+1)
      (fun p => (ComplexCanonical.hierarchyJet P kernelReferenceRoot z (k+1)).cusp p)
      ((ComplexCanonical.hierarchyJet P kernelReferenceRoot z (k+1)).genus 2)
      (a .genus) (a .cusp) hη hγ (hconst .cusp)
      ((ComplexCanonical.hierarchy_unit_constants P kernelReferenceRoot z (k+1)).2.1 1)
      hη' (fun i hi => hc' 1 i le_rfl hi) (fun i hi => hc' 3 i (by omega) hi)
    rw [← actual_descent_coefficient_step] at hd
    apply (div_le_iff₀ (by unfold scalarOrderWeight; positivity)).mpr
    convert hd using 1
    dsimp only [target]
    ring
  have hraw : rawCoefficientSup P Ω M (k+1) .descent ≤
      ENNReal.ofReal (Real.exp (12/(M : ℝ))*PowerSeries.coeff (k+1) target) :=
    iSup_le fun z => iSup_le fun hz => ENNReal.ofReal_le_ofReal (hbound z hz)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hraw
  rw [← (ha .descent (k+1)).2.2, ENNReal.toReal_ofReal (ha .descent (k+1)).2.1,
    ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le htpos)] at hreal
  simpa only [target, mul_assoc, PowerSeries.coeff_C_mul] using hreal

end WP.V5.PolynomialCertificate
