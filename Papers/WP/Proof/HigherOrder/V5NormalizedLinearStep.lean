import Papers.WP.Proof.HigherOrder.V5ProfileNormalization
import Papers.WP.Proof.HigherOrder.V5GevreyMajorantBudgets

/-! The genuine FE3 operators consume only lower-order normalized coefficients. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma actual_linear_lower_order_step {ρ σ₁ K : ℝ}
    (hρ : 0 < ρ) (hgap : Real.exp σ₁ < ρ) (hK : 0 < K) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (R : ℂ → ℂ) (z : ℂ),
      (∀ l : ℕ, ‖WP.Analysis.complexWeightCoeff R l z‖ ≤ K / ρ ^ l) →
      ∀ (σ₀ M a : ℝ) (N : ℕ) (t : ℕ) (d : List ℕ), 0 ≤ σ₀ → 0 < M → 0 < a → a ≤ M →
      σ₀ + a ≤ σ₁ → 1 ≤ N → ∀ (F : ComplexCanonical.HierarchyJet) (e c g : WP.HigherOrder.Series),
      (∀ i, 0 ≤ PowerSeries.coeff i e) → (∀ i, 0 ≤ PowerSeries.coeff i c) →
      (∀ i, 0 ≤ PowerSeries.coeff i g) → PowerSeries.coeff 0 g = 1 →
      (∀ i : ℕ, i ≤ N - 1 → ∀ v : List ℕ,
        ‖PowerSeries.coeff i (F.profile v)‖ ≤
          exponentialOrderScale M (a * N / (N + 1 : ℕ)) v.length i ^ i * PowerSeries.coeff i e *
            Real.exp ((σ₀ + a * N / (N + 1 : ℕ)) * v.sum)) →
      (∀ i : ℕ, i ≤ N - 1 → ∀ q : ℕ, 1 ≤ q → ‖PowerSeries.coeff i (F.cusp q)‖ ≤
        exponentialOrderScale M a q i ^ i * PowerSeries.coeff i c) →
      (∀ i : ℕ, i ≤ N - 1 → ∀ q : ℕ, 1 ≤ q → ‖PowerSeries.coeff i (F.genus q)‖ ≤
        exponentialOrderScale M a q i ^ i * PowerSeries.coeff i g) →
      ‖PowerSeries.coeff N (ComplexCanonical.mergerSeries R z F t d + ComplexCanonical.nonseparatingSeries R z F t d)‖ ≤
        C₀ * ‖ComplexCanonical.kernelA R z‖ * (2 * ((t :: d).sum : ℝ) + (t :: d).length + 1) *
          (exponentialOrderScale M a (t :: d).length N + 1) ^ (N - 1) *
            PowerSeries.coeff (N - 1) (((PowerSeries.exp ℝ) ^ 3) * c * g * e) *
              Real.exp ((σ₀ + a * N / (N + 1 : ℕ)) * (t :: d).sum) := by
  obtain ⟨Cm, hCm, hmerger⟩ := actual_mergerSeries_exponential_majorant hρ hgap hK
  obtain ⟨Ch, hCh, hhandle⟩ := actual_nonseparatingSeries_exponential_majorant hρ hgap hK
  refine ⟨Cm + 2 * Ch, by positivity, ?_⟩
  intro R z hw σ₀ M a N t d hσ₀ hM ha haM hσ₁ hN F e c g he hc hg hg0 hprofile hcusp hgenus
  let p := (t :: d).length
  let Z := exponentialOrderScale M a p N
  let S := Z + 1
  let a' := a * N / (N + 1 : ℕ)
  let σL := σ₀ + a'
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ha' : 0 < a' := by dsimp [a']; positivity
  have ha'a : a' ≤ a := by
    dsimp only [a']
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (N + 1 : ℕ))).mpr
    push_cast
    nlinarith
  have hσL0 : 0 ≤ σL := by dsimp [σL]; linarith
  have hσL1 : σL ≤ σ₁ := by dsimp [σL]; linarith
  have hZ0 : 0 ≤ Z := exponentialOrderScale_nonneg hM.le ha p N
  have hS0 : 0 ≤ S := by dsimp [S]; positivity
  have hNS : (N : ℝ) ≤ S := (order_le_exponentialOrderScale ha haM).trans (by dsimp [S]; linarith)
  have hprof (i : ℕ) (hi : i ≤ N - 1) (v : List ℕ) (hv : v.length ≤ p + 1) :
      ‖PowerSeries.coeff i (F.profile v)‖ ≤ S ^ i * PowerSeries.coeff i e * Real.exp (σL * v.sum) := by
    have hb := hprofile i hi v
    have hscale := common_child_weight_le_parent_add_one hM.le ha hN (by omega : i < N) hv
    have hw0 : 0 ≤ exponentialOrderScale M a' v.length i := exponentialOrderScale_nonneg hM.le ha' _ _
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0 hscale i) (he i)) (Real.exp_pos _).le)
  have hscalar (f : ℕ → PowerSeries ℂ) (C : WP.HigherOrder.Series) (hC : ∀ i, 0 ≤ PowerSeries.coeff i C)
      (hOld : ∀ i : ℕ, i ≤ N - 1 → ∀ q : ℕ, 1 ≤ q → ‖PowerSeries.coeff i (f q)‖ ≤
        exponentialOrderScale M a q i ^ i * PowerSeries.coeff i C)
      (i : ℕ) (hi : i ≤ N - 1) (q : ℕ) (hq : 1 ≤ q) (hqp : q ≤ p + 1) :
      ‖PowerSeries.coeff i (f q)‖ ≤ S ^ i * PowerSeries.coeff i C := by
    have hscale : exponentialOrderScale M a q i ≤ Z := shifted_marking_order_scale_le ha haM hqp (by omega)
    have hscale' : exponentialOrderScale M a q i ≤ S := hscale.trans (by dsimp [S]; linarith)
    exact (hOld i hi q hq).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (exponentialOrderScale_nonneg hM.le ha _ _) hscale' i) (hC i))
  have hm := hmerger R z hw σL S (N - 1) hσL0 hσL1 (by simpa only [Nat.sub_add_cancel hN] using hNS)
    F e c he hc t d
    (fun i hi v hv => hprof i hi v (by dsimp [p]; omega))
    (fun i hi hlen => hscalar F.cusp c hc hcusp i hi d.length hlen (by dsimp [p]; omega))
  have hh := hhandle R z hw σL S (N - 1) hσL0 hσL1 (by simpa only [Nat.sub_add_cancel hN] using hNS)
    F e c g he hc hg t d
    (fun i hi v hv => hprof i hi v (by dsimp [p]; omega))
    (fun i hi => hscalar F.cusp c hc hcusp i hi (d.length + 2) (by omega) (by dsimp [p]; omega))
    (fun i hi => hscalar F.genus g hg hgenus i hi (d.length + 1) (by omega) (by dsimp [p]; omega))
  rw [Nat.sub_add_cancel hN] at hm hh
  have hEco : ∀ n, 0 ≤ PowerSeries.coeff n (((PowerSeries.exp ℝ) ^ 3) * c * e) :=
    coeff_mul_nonneg (coeff_mul_nonneg (coeff_pow_nonneg exp_coeff_nonneg 3) hc) he
  have hQ : PowerSeries.coeff (N - 1) (((PowerSeries.exp ℝ) ^ 3) * c * e) ≤
      PowerSeries.coeff (N - 1) (((PowerSeries.exp ℝ) ^ 3) * c * g * e) := by
    have hb := coeff_le_mul_unit_right _ g hEco hg hg0 (N - 1)
    have hser : (((PowerSeries.exp ℝ) ^ 3) * c * e) * g = ((PowerSeries.exp ℝ) ^ 3) * c * g * e := by ring
    rw [hser] at hb
    exact hb
  have hm' := hm.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hQ (by positivity)) (Real.exp_pos _).le)
  rw [map_add]
  exact ((norm_add_le _ _).trans (add_le_add hm' hh)).trans_eq (by dsimp [S, Z, p, σL, a']; ring)

#print axioms actual_linear_lower_order_step

end WP.HigherOrder.V5
