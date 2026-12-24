import Papers.WP.Proof.HigherOrder.V5CanonicalProfileStep
import Papers.WP.Proof.HigherOrder.V5CanonicalCuspStep
import Papers.WP.Proof.HigherOrder.V5CanonicalGenusStep
import Papers.WP.Proof.HigherOrder.V5CanonicalDescentStep
import Papers.WP.Proof.HigherOrder.ComplexHierarchyStability

/-! Induction on the actual four-stage hierarchy, with one power per order. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries ComplexCanonical

def GevreyJetInvariant (M A σ₀ : ℝ) (N : ℕ) (F : ComplexCanonical.HierarchyJet)
    (U : Fin 7 → WP.HigherOrder.Series) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ A →
  (∀ i : ℕ, i ≤ N → ∀ d : List ℕ, ‖PowerSeries.coeff i (F.profile d)‖ ≤
    exponentialOrderScale M a d.length i ^ i * PowerSeries.coeff i (gevreySolutionUnit U 2) * Real.exp ((σ₀ + a) * d.sum)) ∧
  (∀ i : ℕ, i ≤ N → ∀ p : ℕ, 1 ≤ p → ‖PowerSeries.coeff i (F.cusp p)‖ ≤
    exponentialOrderScale M a p i ^ i * PowerSeries.coeff i (gevreySolutionUnit U 3)) ∧
  (∀ i : ℕ, i ≤ N → ∀ p : ℕ, 2 ≤ p → ‖PowerSeries.coeff i (F.genus p)‖ ≤
    exponentialOrderScale M a p i ^ i * PowerSeries.coeff i (gevreySolutionUnit U 4)) ∧
  (∀ i : ℕ, i ≤ N → ‖PowerSeries.coeff i (F.genus 1)‖ ≤
    exponentialOrderScale M a 1 i ^ i * PowerSeries.coeff i (gevreySolutionUnit U 6))

lemma GevreyJetInvariant.genus_all {M A σ₀ : ℝ} {N b : ℕ} {F : ComplexCanonical.HierarchyJet}
    {U : Fin 7 → WP.HigherOrder.Series} (hI : GevreyJetInvariant M A σ₀ N F U)
    (hb : 1 ≤ b) (h0 : zeroConstant U) (hfixed : formalFixedPoint (gevreyMajorantSystem b) U)
    (hU : ∀ i j, 0 ≤ PowerSeries.coeff j (U i)) (hM : 0 ≤ M)
    (a : ℝ) (ha : 0 < a) (haA : a ≤ A) (i : ℕ) (hi : i ≤ N) (p : ℕ) (hp : 1 ≤ p) :
    ‖PowerSeries.coeff i (F.genus p)‖ ≤ exponentialOrderScale M a p i ^ i * PowerSeries.coeff i (gevreySolutionUnit U 6) := by
  by_cases hp1 : p = 1
  · subst p; exact (hI a ha haA).2.2.2 i hi
  · exact ((hI a ha haA).2.2.1 i hi p (by omega)).trans
      (mul_le_mul_of_nonneg_left (gevrey_descent_dominates_high_genus b hb U h0 hfixed hU i)
        (pow_nonneg (exponentialOrderScale_nonneg hM ha _ _) _))

lemma baseJet_gevrey_invariant (M A σ₀ : ℝ) (hσ : 0 ≤ σ₀)
    (U : Fin 7 → WP.HigherOrder.Series) (h0 : zeroConstant U) :
    GevreyJetInvariant M A σ₀ 0 ComplexCanonical.baseJet U := by
  intro a ha haA
  have hz (i : ℕ) (hi : i ≤ 0) : i = 0 := by omega
  have h2 := gevreySolutionUnit_coeff_zero U h0 2
  have h3 := gevreySolutionUnit_coeff_zero U h0 3
  have h4 := gevreySolutionUnit_coeff_zero U h0 4
  have h6 := gevreySolutionUnit_coeff_zero U h0 6
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi d
    have := hz i hi
    subst i
    simpa only [ComplexCanonical.baseJet, PowerSeries.coeff_one, ite_true, norm_one, pow_zero, h2, one_mul] using
      (Real.one_le_exp (mul_nonneg (by linarith : 0 ≤ σ₀ + a) (Nat.cast_nonneg d.sum)))
  · intro i hi p hp
    have := hz i hi
    subst i
    simp only [ComplexCanonical.baseJet, PowerSeries.coeff_one, ite_true, norm_one, pow_zero, h3, one_mul, le_refl]
  · intro i hi p hp
    have := hz i hi
    subst i
    simp only [ComplexCanonical.baseJet, PowerSeries.coeff_one, ite_true, norm_one, pow_zero, h4, one_mul, le_refl]
  · intro i hi
    have := hz i hi
    subst i
    simp only [ComplexCanonical.baseJet, PowerSeries.coeff_one, ite_true, norm_one, pow_zero, h6, one_mul, le_refl]

lemma nextJet_gevrey_invariant (ρ σ₀ σ₁ K A A₀ : ℝ)
    (hρ : 1 < ρ) (hgap : Real.exp σ₁ < ρ) (hK : 0 < K) (hσ₀ : 0 < σ₀)
    (hA : 0 < A) (hσ₁ : σ₀ + A ≤ σ₁) (hA₀ : 0 < A₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℝ, 2 ≤ M → 2 * A ≤ M →
      ∀ (P : PsiTheory) (R : ℂ → ℂ) (z : ℂ),
      (∀ l : ℕ, ‖WP.Analysis.complexWeightCoeff R l z‖ ≤ K / ρ ^ l) →
      (∀ l : ℕ, ‖WP.Analysis.complexDilatonCoefficient R l z‖ ≤ K / ρ ^ l) →
      ‖ComplexCanonical.kernelA R z‖ ≤ A₀ → ‖(ComplexCanonical.kernelA R z)⁻¹‖ ≤ A₀ → ∀ T : ℝ, 1 ≤ T →
      (∀ v : ℕ, ∀ d : List ℕ, Stable v d.length → ‖ComplexCanonical.smallW P R z v d‖ ≤
        Real.Gamma (complexity v d.length : ℝ) * T ^ complexity v d.length) →
      ∀ b : ℕ, B + 6 * T * A₀ * Real.exp 1 ≤ (b : ℝ) → ∀ U : Fin 7 → WP.HigherOrder.Series,
      zeroConstant U → formalFixedPoint (gevreyMajorantSystem b) U → (∀ i j, 0 ≤ PowerSeries.coeff j (U i)) →
      ∀ N : ℕ, 1 ≤ N → ∀ F : ComplexCanonical.HierarchyJet,
      (∀ q, PowerSeries.constantCoeff (F.cusp q) = 1) → (∀ q, PowerSeries.constantCoeff (F.genus q) = 1) →
      GevreyJetInvariant M A σ₀ (N - 1) F U → GevreyJetInvariant M A σ₀ N (ComplexCanonical.nextJet P R z N F) U := by
  obtain ⟨B₁, hB₁, hprofile⟩ := actual_profileAtOrder_gevrey_budget ρ σ₀ σ₁ K A A₀
    (by linarith) hgap hK hσ₀ hA hσ₁ hA₀
  obtain ⟨B₂, hB₂, hcusp⟩ := actual_cuspSeries_gevrey_budget ρ σ₀ σ₁ K A A₀ hρ hgap hK hσ₀ hA hσ₁ hA₀
  refine ⟨B₁ + B₂ + Real.exp σ₁ + Real.exp 1 + 6, by positivity, ?_⟩
  intro M hM hMA P R z hw hd hAz hAi T hT hsmall b hb U h0 hfixed hU N hN F hc0 hg0 hOld
  have hM0 : 0 ≤ M := by linarith
  have hTA : 0 ≤ 6 * T * A₀ * Real.exp 1 := by positivity
  have hb1 : 1 ≤ b := by
    have hh : (1 : ℝ) ≤ b := by linarith [Real.exp_pos σ₁, Real.exp_pos 1]
    exact_mod_cast hh
  let profiles := fun d => ComplexCanonical.setCoeff (F.profile d) N (ComplexCanonical.profileAtOrder P R z F N d)
  let cusps := fun p => ComplexCanonical.setCoeff (F.cusp p) N (PowerSeries.coeff N (ComplexCanonical.cuspSeries R z profiles p))
  let highGenus := fun p => ComplexCanonical.setCoeff (F.genus p) N (PowerSeries.coeff N (ComplexCanonical.genusSeries P R z F profiles N p))
  have hCurrentProfile (a : ℝ) (ha : 0 < a) (haA : a ≤ A) (d : List ℕ) :
      ‖ComplexCanonical.profileAtOrder P R z F N d‖ ≤ exponentialOrderScale M a d.length N ^ N *
        PowerSeries.coeff N (gevreySolutionUnit U 2) * Real.exp ((σ₀ + a) * d.sum) :=
    hprofile M hM hMA P R z hw hAz T hT hsmall b (by linarith [Real.exp_pos σ₁, Real.exp_pos 1])
      U h0 hfixed hU N hN F hc0 hg0 (fun a ha haA => (hOld a ha haA).1)
      (fun a ha haA => (hOld a ha haA).2.1)
      (fun a ha haA => hOld.genus_all hb1 h0 hfixed hU hM0 a ha haA) a ha haA d
  have hProfiles (a : ℝ) (ha : 0 < a) (haA : a ≤ A) (i : ℕ) (hi : i ≤ N) (d : List ℕ) :
      ‖PowerSeries.coeff i (profiles d)‖ ≤ exponentialOrderScale M a d.length i ^ i *
        PowerSeries.coeff i (gevreySolutionUnit U 2) * Real.exp ((σ₀ + a) * d.sum) := by
    by_cases hin : i = N
    · subst i
      simpa only [profiles, ComplexCanonical.setCoeff, PowerSeries.coeff_mk, if_pos rfl, ite_true] using hCurrentProfile a ha haA d
    · simp only [profiles, ComplexCanonical.setCoeff, PowerSeries.coeff_mk, if_neg hin]
      exact (hOld a ha haA).1 i (by omega) d
  have hCurrentCusp (a : ℝ) (ha : 0 < a) (haA : a ≤ A) (p : ℕ) (hp : 1 ≤ p) :
      ‖PowerSeries.coeff N (ComplexCanonical.cuspSeries R z profiles p)‖ ≤ exponentialOrderScale M a p N ^ N *
        PowerSeries.coeff N (gevreySolutionUnit U 3) :=
    hcusp M hM hMA R z hd hAi b (by linarith [Real.exp_pos σ₁, Real.exp_pos 1]) U h0 hfixed hU N hN profiles hProfiles a ha haA p hp
  have hCusps (a : ℝ) (ha : 0 < a) (haA : a ≤ A) (i : ℕ) (hi : i ≤ N) (p : ℕ) (hp : 1 ≤ p) :
      ‖PowerSeries.coeff i (cusps p)‖ ≤ exponentialOrderScale M a p i ^ i * PowerSeries.coeff i (gevreySolutionUnit U 3) := by
    by_cases hin : i = N
    · subst i
      simpa only [cusps, ComplexCanonical.setCoeff, PowerSeries.coeff_mk, if_pos rfl, ite_true] using hCurrentCusp a ha haA p hp
    · simp only [cusps, ComplexCanonical.setCoeff, PowerSeries.coeff_mk, if_neg hin]
      exact (hOld a ha haA).2.1 i (by omega) p hp
  have hCurrentHigh (a : ℝ) (ha : 0 < a) (haA : a ≤ A) (p : ℕ) (hp : 2 ≤ p) :
      ‖PowerSeries.coeff N (ComplexCanonical.genusSeries P R z F profiles N p)‖ ≤ exponentialOrderScale M a p N ^ N *
        PowerSeries.coeff N (gevreySolutionUnit U 4) := by
    apply actual_genusSeries_gevrey_budget P R z σ₀ σ₁ M a T hM0 ha (by linarith) (by linarith) hT hsmall b
      ?_ U h0 hfixed hU N hN F profiles (hProfiles a ha haA N le_rfl) (hOld a ha haA).2.1
      (hOld.genus_all hb1 h0 hfixed hU hM0 a ha haA) p hp
    have hmul := mul_le_mul_of_nonneg_left hAz (by positivity : 0 ≤ 2 * T * Real.exp 1)
    nlinarith [Real.exp_pos 1]
  have hNext (a : ℝ) (ha : 0 < a) (haA : a ≤ A) (i : ℕ) (hi : i ≤ N) :
      ‖PowerSeries.coeff i (highGenus 2)‖ ≤ exponentialOrderScale M a 2 i ^ i * PowerSeries.coeff i (gevreySolutionUnit U 4) := by
    by_cases hin : i = N
    · subst i
      simpa only [highGenus, ComplexCanonical.setCoeff, PowerSeries.coeff_mk, if_pos rfl, ite_true] using hCurrentHigh a ha haA 2 (by omega)
    · simp only [highGenus, ComplexCanonical.setCoeff, PowerSeries.coeff_mk, if_neg hin]
      exact (hOld a ha haA).2.2.1 i (by omega) 2 (by omega)
  have hcusps0 : PowerSeries.constantCoeff (cusps 1) = 1 := by
    dsimp only [cusps]
    rw [ComplexCanonical.setCoeff_constant _ _ _ (by omega), hc0]
  have hOne (a : ℝ) (ha : 0 < a) (haA : a ≤ A) :=
    actual_descendGenus_gevrey_budget M a (by linarith) ha (by linarith) b
      (by linarith [Real.exp_pos σ₁]) U h0 hfixed hU N hN cusps (highGenus 2) hcusps0 (hNext a ha haA) (hCusps a ha haA)
  intro a ha haA
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi d
    by_cases hin : i = N
    · subst i
      change ‖PowerSeries.coeff N (profiles d)‖ ≤ _
      exact hProfiles a ha haA N le_rfl d
    · rw [(ComplexCanonical.nextJet_coeff_below P R z N F i (by omega)).1 d]
      exact (hOld a ha haA).1 i (by omega) d
  · intro i hi p hp
    by_cases hin : i = N
    · subst i
      change ‖PowerSeries.coeff N (cusps p)‖ ≤ _
      exact hCusps a ha haA N le_rfl p hp
    · rw [(ComplexCanonical.nextJet_coeff_below P R z N F i (by omega)).2.1 p]
      exact (hOld a ha haA).2.1 i (by omega) p hp
  · intro i hi p hp
    by_cases hin : i = N
    · subst i
      have hp0 : p ≠ 0 := by omega
      have hp1 : p ≠ 1 := by omega
      change ‖PowerSeries.coeff N (if p = 0 then _ else if p = 1 then _ else highGenus p)‖ ≤ _
      rw [if_neg hp0, if_neg hp1]
      simpa only [highGenus, ComplexCanonical.setCoeff, PowerSeries.coeff_mk, if_pos rfl, ite_true] using hCurrentHigh a ha haA p hp
    · rw [(ComplexCanonical.nextJet_coeff_below P R z N F i (by omega)).2.2 p]
      exact (hOld a ha haA).2.2.1 i (by omega) p hp
  · intro i hi
    by_cases hin : i = N
    · subst i
      change ‖PowerSeries.coeff N (ComplexCanonical.setCoeff (F.genus 1) N (PowerSeries.coeff N (ComplexCanonical.descendGenus cusps (highGenus 2) 1)))‖ ≤ _
      simpa only [ComplexCanonical.setCoeff, PowerSeries.coeff_mk, if_pos rfl, ite_true] using hOne a ha haA
    · rw [(ComplexCanonical.nextJet_coeff_below P R z N F i (by omega)).2.2 1]
      exact (hOld a ha haA).2.2.2 i (by omega)

lemma hierarchyJet_gevrey_invariant (ρ σ₀ σ₁ K A A₀ : ℝ)
    (hρ : 1 < ρ) (hgap : Real.exp σ₁ < ρ) (hK : 0 < K) (hσ₀ : 0 < σ₀)
    (hA : 0 < A) (hσ₁ : σ₀ + A ≤ σ₁) (hA₀ : 0 < A₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℝ, 2 ≤ M → 2 * A ≤ M →
      ∀ (P : PsiTheory) (R : ℂ → ℂ) (z : ℂ),
      (∀ l : ℕ, ‖WP.Analysis.complexWeightCoeff R l z‖ ≤ K / ρ ^ l) →
      (∀ l : ℕ, ‖WP.Analysis.complexDilatonCoefficient R l z‖ ≤ K / ρ ^ l) →
      ‖ComplexCanonical.kernelA R z‖ ≤ A₀ → ‖(ComplexCanonical.kernelA R z)⁻¹‖ ≤ A₀ → ∀ T : ℝ, 1 ≤ T →
      (∀ v : ℕ, ∀ d : List ℕ, Stable v d.length → ‖ComplexCanonical.smallW P R z v d‖ ≤
        Real.Gamma (complexity v d.length : ℝ) * T ^ complexity v d.length) →
      ∀ b : ℕ, B + 6 * T * A₀ * Real.exp 1 ≤ (b : ℝ) → ∀ U : Fin 7 → WP.HigherOrder.Series,
      zeroConstant U → formalFixedPoint (gevreyMajorantSystem b) U → (∀ i j, 0 ≤ PowerSeries.coeff j (U i)) →
      ∀ N : ℕ, GevreyJetInvariant M A σ₀ N (ComplexCanonical.hierarchyJet P R z N) U := by
  obtain ⟨B, hB, hStep⟩ := nextJet_gevrey_invariant ρ σ₀ σ₁ K A A₀ hρ hgap hK hσ₀ hA hσ₁ hA₀
  refine ⟨B, hB, ?_⟩
  intro M hM hMA P R z hw hd hAz hAi T hT hsmall b hb U h0 hfixed hU N
  induction N with
  | zero => exact baseJet_gevrey_invariant M A σ₀ hσ₀.le U h0
  | succ N ih =>
    change GevreyJetInvariant M A σ₀ (N + 1) (ComplexCanonical.nextJet P R z (N + 1) (ComplexCanonical.hierarchyJet P R z N)) U
    apply hStep M hM hMA P R z hw hd hAz hAi T hT hsmall b hb U h0 hfixed hU (N + 1) (by omega) (ComplexCanonical.hierarchyJet P R z N)
    · exact (ComplexCanonical.hierarchy_unit_constants P R z N).2.1
    · exact (ComplexCanonical.hierarchy_unit_constants P R z N).2.2
    · simpa only [Nat.add_sub_cancel] using ih

#print axioms GevreyJetInvariant.genus_all
#print axioms baseJet_gevrey_invariant
#print axioms nextJet_gevrey_invariant
#print axioms hierarchyJet_gevrey_invariant
end WP.HigherOrder.V5
