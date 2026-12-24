import Papers.WP.Proof.HigherOrder.V5NormalizedLinearStep
import Papers.WP.Proof.HigherOrder.V5NormalizedSeparatingStep

/-! One genuinely proved current profile update from strictly lower orders.
The child exponent stays in the same positive exponent interval. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma actual_profileAtOrder_lower_order_step (ρ σ₀ σ₁ K A A₀ : ℝ)
    (hρ : 0 < ρ) (hgap : Real.exp σ₁ < ρ) (hK : 0 < K) (hσ₀ : 0 < σ₀)
    (hA : 0 < A) (hσ₁ : σ₀ + A ≤ σ₁) (hA₀ : 0 < A₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℝ, 2 ≤ M → 2 * A ≤ M →
      ∀ (P : PsiTheory) (R : ℂ → ℂ) (z : ℂ),
      (∀ l : ℕ, ‖WP.Analysis.complexWeightCoeff R l z‖ ≤ K / ρ ^ l) →
      ‖ComplexCanonical.kernelA R z‖ ≤ A₀ → ∀ T : ℝ, 1 ≤ T →
      (∀ v : ℕ, ∀ b : List ℕ, Stable v b.length → ‖ComplexCanonical.smallW P R z v b‖ ≤
        Real.Gamma (complexity v b.length : ℝ) * T ^ complexity v b.length) →
      ∀ (N : ℕ), 1 ≤ N → ∀ (F : ComplexCanonical.HierarchyJet) (e c g : WP.HigherOrder.Series),
      (∀ i, 0 ≤ PowerSeries.coeff i e) → (∀ i, 0 ≤ PowerSeries.coeff i c) → (∀ i, 0 ≤ PowerSeries.coeff i g) →
      PowerSeries.coeff 0 g = 1 → (∀ q, PowerSeries.constantCoeff (F.cusp q) = 1) →
      (∀ q, PowerSeries.constantCoeff (F.genus q) = 1) →
      (∀ a : ℝ, 0 < a → a ≤ A → ∀ i : ℕ, i ≤ N - 1 → ∀ v : List ℕ,
        ‖PowerSeries.coeff i (F.profile v)‖ ≤ exponentialOrderScale M a v.length i ^ i *
          PowerSeries.coeff i e * Real.exp ((σ₀ + a) * v.sum)) →
      (∀ a : ℝ, 0 < a → a ≤ A → ∀ i : ℕ, i ≤ N - 1 → ∀ q : ℕ, 1 ≤ q →
        ‖PowerSeries.coeff i (F.cusp q)‖ ≤ exponentialOrderScale M a q i ^ i * PowerSeries.coeff i c) →
      (∀ a : ℝ, 0 < a → a ≤ A → ∀ i : ℕ, i ≤ N - 1 → ∀ q : ℕ, 1 ≤ q →
        ‖PowerSeries.coeff i (F.genus q)‖ ≤ exponentialOrderScale M a q i ^ i * PowerSeries.coeff i g) →
      ∀ a : ℝ, 0 < a → a ≤ A → ∀ d : List ℕ, 1 ≤ d.length →
      ‖ComplexCanonical.profileAtOrder P R z F N d‖ ≤ B * exponentialOrderScale M a d.length N ^ N *
        Real.exp ((σ₀ + a) * d.sum) *
          (PowerSeries.coeff (N - 1) (((PowerSeries.exp ℝ) ^ 3) * c * g * e) +
            PowerSeries.coeff N (exponentialSeparatingMajorant N
              (3 * T * ‖ComplexCanonical.kernelA R z‖ * Real.exp 1) e c g)) := by
  obtain ⟨CL, hCL, hlinear⟩ := actual_linear_lower_order_step hρ hgap hK
  obtain ⟨CS, hCS, hsep⟩ := actual_separating_lower_order_step hρ hgap hK
  let den := Real.exp σ₀ - 1
  have hden : 0 < den := sub_pos.mpr (Real.one_lt_exp_iff.mpr hσ₀)
  let Lc := 12 * (CL * A₀) * Real.exp 1 / den
  let Sc := CS / den
  let B := Lc + Sc + 1
  have hLc : 0 < Lc := by dsimp [Lc]; positivity
  have hSc : 0 < Sc := by dsimp [Sc]; positivity
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro M hM hMA P R z hw hAz T hT hsmall N hN F e c g he hc hg hg0 hc0 hg0F hprofile hcusp hgenus a ha haA d hd
  have hM0 : 0 < M := by linarith
  have haM : a ≤ M := by linarith
  have hσa : σ₀ + a ≤ σ₁ := by linarith
  let a' := a * N / (N + 1 : ℕ)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ha' : 0 < a' := by dsimp [a']; positivity
  have ha'a : a' ≤ a := by
    dsimp only [a']
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (N + 1 : ℕ))).mpr
    push_cast
    nlinarith
  have ha'A : a' ≤ A := ha'a.trans haA
  let Z := exponentialOrderScale M a d.length N
  let QL := PowerSeries.coeff (N - 1) (((PowerSeries.exp ℝ) ^ 3) * c * g * e)
  let QS := PowerSeries.coeff N (exponentialSeparatingMajorant N
    (3 * T * ‖ComplexCanonical.kernelA R z‖ * Real.exp 1) e c g)
  have hQL : 0 ≤ QL := coeff_mul_nonneg (coeff_mul_nonneg
    (coeff_mul_nonneg (coeff_pow_nonneg exp_coeff_nonneg 3) hc) hg) he _
  have hQS : 0 ≤ QS := by
    dsimp only [QS]
    rw [exponentialSeparatingMajorant_coeff]
    apply Finset.sum_nonneg
    intro u hu
    apply Finset.sum_nonneg
    intro s hs
    split_ifs
    · exact mul_nonneg (by positivity) (coeff_mul_nonneg geometricMajorant_coeff_nonneg
        (coeff_mul_nonneg (coeff_mul_nonneg (coeff_pow_nonneg hc _) (coeff_pow_nonneg hg _)) he) _)
    · exact le_rfl
  have hLin (i : ℕ) (hi : i ∈ Finset.range d.length) (t : ℕ) (ht : t ∈ Finset.range d[i]!) :
      let v := beforeCoordinate d i t
      ‖PowerSeries.coeff N (ComplexCanonical.mergerSeries R z F v[i]! (v.eraseIdx i) +
        ComplexCanonical.nonseparatingSeries R z F v[i]! (v.eraseIdx i))‖ ≤
        (CL * A₀) * (Z + 1) ^ (N - 1) * QL *
          (2 * (v.sum : ℝ) + d.length + 1) * Real.exp ((σ₀ + a * N / (N + 1 : ℕ)) * v.sum) := by
    let v := beforeCoordinate d i t
    have hiv : i < v.length := by simpa only [v, beforeCoordinate_length] using Finset.mem_range.mp hi
    obtain ⟨hsum, hlen⟩ := sum_eraseIdx_component v i hiv
    have hLen : (v[i]! :: v.eraseIdx i).length = d.length := by simp only [List.length_cons]; rw [hlen]; exact beforeCoordinate_length d i t
    have hSum : (v[i]! :: v.eraseIdx i).sum = v.sum := by simp only [List.sum_cons]; omega
    have hb := hlinear R z hw σ₀ M a N v[i]! (v.eraseIdx i) hσ₀.le hM0 ha haM hσa hN F e c g he hc hg hg0
      (hprofile a' ha' ha'A) (hcusp a ha haA) (hgenus a ha haA)
    rw [hLen, hSum] at hb
    have hfactor : 0 ≤ CL * (2 * (v.sum : ℝ) + d.length + 1) * (Z + 1) ^ (N - 1) * QL *
        Real.exp ((σ₀ + a * N / (N + 1 : ℕ)) * v.sum) := by
      have hZ : 0 < Z := exponentialOrderScale_pos hM0 ha hN
      positivity
    have hscale := mul_le_mul_of_nonneg_right hAz hfactor
    apply hb.trans
    calc
      _ = ‖ComplexCanonical.kernelA R z‖ *
          (CL * (2 * (v.sum : ℝ) + d.length + 1) * (Z + 1) ^ (N - 1) * QL *
            Real.exp ((σ₀ + a * N / (N + 1 : ℕ)) * v.sum)) := by ring
      _ ≤ A₀ * (CL * (2 * (v.sum : ℝ) + d.length + 1) * (Z + 1) ^ (N - 1) * QL *
          Real.exp ((σ₀ + a * N / (N + 1 : ℕ)) * v.sum)) := hscale
      _ = _ := by ring
  have hSep (i : ℕ) (hi : i ∈ Finset.range d.length) (t : ℕ) (ht : t ∈ Finset.range d[i]!) :
      let v := beforeCoordinate d i t
      ‖PowerSeries.coeff N (ComplexCanonical.separatingSeries P R z F N v[i]! (v.eraseIdx i))‖ ≤
        CS * Z ^ N * QS * Real.exp ((σ₀ + a) * v.sum) := by
    let v := beforeCoordinate d i t
    have hiv : i < v.length := by simpa only [v, beforeCoordinate_length] using Finset.mem_range.mp hi
    obtain ⟨hsum, hlen⟩ := sum_eraseIdx_component v i hiv
    have hLen : (v[i]! :: v.eraseIdx i).length = d.length := by simp only [List.length_cons]; rw [hlen]; exact beforeCoordinate_length d i t
    have hSum : (v[i]! :: v.eraseIdx i).sum = v.sum := by simp only [List.sum_cons]; omega
    have hb := hsep P R z hw σ₀ M a T N v[i]! (v.eraseIdx i) hσ₀.le hM0 ha haM hσa hN hT
      F e c g he hc hg hc0 hg0F (hprofile a ha haA) (hcusp a ha haA) (hgenus a ha haA) hsmall
    rw [hLen, hSum] at hb
    exact hb
  have hraw := actual_profile_path_normalization P R z F N d M a σ₀ (CL * A₀) CS QL QS hN hd hM ha haM
    hσ₀ (by positivity) hCS.le hQL hQS hLin hSep
  have hZ : 0 < Z := exponentialOrderScale_pos hM0 ha hN
  have hbudget : Lc * QL + Sc * QS ≤ B * (QL + QS) := by dsimp [B]; nlinarith
  exact hraw.trans ((mul_le_mul_of_nonneg_left hbudget
    (mul_nonneg (pow_nonneg hZ.le _) (Real.exp_pos _).le)).trans_eq (by dsimp [B, Lc, Sc, den, Z]; ring))

#print axioms actual_profileAtOrder_lower_order_step

end WP.HigherOrder.V5
