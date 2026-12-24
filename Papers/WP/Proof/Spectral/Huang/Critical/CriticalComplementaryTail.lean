import Papers.WP.Proof.Spectral.Huang.Critical.CriticalTailDomain

noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Spectral
open WP.External Real Finset Filter
open scoped Topology

lemma exp_log_power (x : ℝ) (hx : 0 < x) (r : ℕ) :
    exp ((r : ℝ) * log x) = x ^ r := by
  rw [exp_nat_mul, exp_log hx]

lemma critical_deep_ratio {g n N b R J : ℕ} {F : ℝ}
    (hg : 0 < g)
    (hcost : (R + 1 : ℝ) * log g + (n : ℝ) * log (b + 1 : ℝ) +
      2 * (b : ℝ) * log (N + 1 : ℝ) ≤ F)
    (habsorb : F ≤ (N : ℝ) * log (64 * (n + 1 : ℝ)) / (128 * (n + 1 : ℝ)))
    (hchoose : exp ((N : ℝ) * log (64 * (n + 1 : ℝ)) / (128 * (n + 1 : ℝ))) ≤
      (Nat.choose N J : ℝ)) :
    (b + 1 : ℝ) ^ n * (N + 1 : ℝ) ^ (2 * b) / (Nat.choose N J : ℝ) ≤
      1 / (g : ℝ) ^ (R + 1) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hc0 : (0 : ℝ) < (Nat.choose N J : ℝ) :=
    (exp_pos _).trans_le hchoose
  have hgp : (0 : ℝ) < (g : ℝ) ^ (R + 1) := pow_pos hg0 _
  have heq : exp ((R + 1 : ℝ) * log g + (n : ℝ) * log (b + 1 : ℝ) +
      2 * (b : ℝ) * log (N + 1 : ℝ)) =
      (g : ℝ) ^ (R + 1) * (b + 1 : ℝ) ^ n * (N + 1 : ℝ) ^ (2 * b) := by
    rw [exp_add, exp_add]
    rw [show (R : ℝ) + 1 = ((R + 1 : ℕ) : ℝ) by norm_cast]
    rw [exp_log_power (g : ℝ) hg0 (R + 1),
      exp_log_power (b + 1 : ℝ) (by positivity) n]
    have hmul : 2 * (b : ℝ) = ((2 * b : ℕ) : ℝ) := by norm_cast
    rw [hmul, exp_log_power (N + 1 : ℝ) (by positivity) (2 * b)]
  have hb := (exp_le_exp.mpr (hcost.trans habsorb)).trans hchoose
  rw [heq] at hb
  apply (div_le_div_iff₀ hc0 hgp).mpr
  nlinarith

lemma patternTail_critical_bound {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (g n h₀ a₀ k R J C : ℕ) (Θ : ℝ)
    (p : CarrierPattern k) (hg : 0 < g) (hC : 4 ≤ C)
    (ht : 2 ≤ carrierOrder h₀ a₀ k R) (hΘ : 0 ≤ Θ)
    (hnear : patternNearTail G p g n h₀ a₀ R J ≤
      Θ * ((C * carrierOrder h₀ a₀ k R : ℕ) : ℝ) ^ (8 * carrierOrder h₀ a₀ k R) /
        (g : ℝ) ^ (R + 1) * (n + 1 : ℝ) ^ (R + 2))
    (hdeep : patternDeepTail G p g n h₀ a₀ R J ≤
      Θ * ((C * carrierOrder h₀ a₀ k R : ℕ) : ℝ) ^ (3 * carrierOrder h₀ a₀ k R) *
        (p.blocks.card + 1 : ℝ) ^ n * (ambientFactorialIndex g n + 1 : ℝ) ^
          (2 * p.blocks.card) / (Nat.choose (ambientFactorialIndex g n) J : ℝ))
    (hratio : (p.blocks.card + 1 : ℝ) ^ n *
      (ambientFactorialIndex g n + 1 : ℝ) ^ (2 * p.blocks.card) /
        (Nat.choose (ambientFactorialIndex g n) J : ℝ) ≤ 1 / (g : ℝ) ^ (R + 1)) :
    patternTail G p g n h₀ a₀ R ≤
      2 * Θ * ((C * carrierOrder h₀ a₀ k R : ℕ) : ℝ) ^ (8 * carrierOrder h₀ a₀ k R) /
        (g : ℝ) ^ (R + 1) * (n + 1 : ℝ) ^ (R + 2) := by
  let t := carrierOrder h₀ a₀ k R
  have hb : (1 : ℝ) ≤ (C * t : ℕ) := by exact_mod_cast (show 1 ≤ C * t by nlinarith)
  have hpow : ((C * t : ℕ) : ℝ) ^ (3 * t) ≤ ((C * t : ℕ) : ℝ) ^ (8 * t) :=
    pow_le_pow_right₀ hb (by omega)
  have hs : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (R + 2) := one_le_pow₀ (by norm_num)
  have hdeep' : patternDeepTail G p g n h₀ a₀ R J ≤
      Θ * ((C * t : ℕ) : ℝ) ^ (8 * t) / (g : ℝ) ^ (R + 1) *
        (n + 1 : ℝ) ^ (R + 2) := by
    calc
      _ ≤ Θ * ((C * t : ℕ) : ℝ) ^ (3 * t) *
          ((p.blocks.card + 1 : ℝ) ^ n * (ambientFactorialIndex g n + 1 : ℝ) ^
            (2 * p.blocks.card) / (Nat.choose (ambientFactorialIndex g n) J : ℝ)) :=
        hdeep.trans_eq (by ring)
      _ ≤ Θ * ((C * t : ℕ) : ℝ) ^ (3 * t) * (1 / (g : ℝ) ^ (R + 1)) :=
        mul_le_mul_of_nonneg_left hratio (mul_nonneg hΘ (by positivity))
      _ ≤ Θ * ((C * t : ℕ) : ℝ) ^ (8 * t) / (g : ℝ) ^ (R + 1) := by
        have hh := mul_le_mul_of_nonneg_left hpow hΘ
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hh
          (by positivity : (0 : ℝ) ≤ ((g : ℝ) ^ (R + 1))⁻¹)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hs
  rw [patternTail_split G p g n h₀ a₀ R J]
  dsimp [t] at hdeep'
  calc
    _ ≤ _ := add_le_add hnear hdeep'
    _ = _ := by ring

lemma critical_graded_prefactor (Θ : ℝ) (C K t : ℕ) (hΘ : 0 ≤ Θ)
    (hCK : C ≤ K) (h4K : 4 ≤ K) (h13K : 13 ≤ K)
    (hΘK : 2 * Θ ≤ K) (ht : 2 ≤ t) :
    ((4 * t : ℕ) : ℝ) ^ (4 * t) * (2 * Θ) *
        ((C * t : ℕ) : ℝ) ^ (8 * t) ≤ ((K * t : ℕ) : ℝ) ^ (K * t) := by
  let A : ℝ := (K * t : ℕ)
  have hA : 1 ≤ A := by dsimp [A]; exact_mod_cast (show 1 ≤ K * t by nlinarith)
  have h1 : ((4 * t : ℕ) : ℝ) ^ (4 * t) ≤ A ^ (4 * t) := by
    dsimp [A]
    gcongr
  have h2 : 2 * Θ ≤ A ^ t := by
    calc
      _ ≤ (K : ℝ) := hΘK
      _ ≤ A := by dsimp [A]; exact_mod_cast (show K ≤ K * t by nlinarith)
      _ ≤ _ := le_self_pow₀ hA (by omega)
  have h3 : ((C * t : ℕ) : ℝ) ^ (8 * t) ≤ A ^ (8 * t) := by
    dsimp [A]
    gcongr
  calc
    _ ≤ A ^ (4 * t) * A ^ t * A ^ (8 * t) := by
      apply mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
        (by positivity) (by positivity)
    _ = A ^ (13 * t) := by rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ _ := pow_le_pow_right₀ hA (Nat.mul_le_mul_right t h13K)

/-- The complete zero-boundary complementary-volume tail on every bounded
critical envelope.  The allocations and volumes are the literal ones in
`HuangCarrierTails`; only the two isolated classical raw estimates are deferred.
The new uniform genus domain, deep absorption, and both finite summations are proved. -/
theorem critical_complementary_volume_tail {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (M θ : ℝ) (hM : 0 < M) (hθ : 0 < θ)
    (hquarter : θ < 1 / 4) (hsmall : θ < 1 / (512 * M ^ 2)) :
    ∃ K : ℕ, 13 ≤ K ∧
      ∀ᶠ g : ℕ in atTop, ∀ n h₀ a₀ k R : ℕ, 1 ≤ k →
        3 ≤ 2 * h₀ + a₀ + k → (n + 1 : ℝ) ≤ M * sqrt g →
        (carrierOrder h₀ a₀ k R : ℝ) ≤ (g : ℝ) ^ θ →
        complementaryVolumeTail G g n h₀ a₀ k R ≤
          ((K * carrierOrder h₀ a₀ k R : ℕ) : ℝ) ^ (K * carrierOrder h₀ a₀ k R) /
            (g : ℝ) ^ (R + 1) * (n + 1 : ℝ) ^ (R + 2) := by
  obtain ⟨κ, hκ, C, hC, hraw⟩ := huang_classical_raw_tail_bounds G
  let Θ : ℝ := exp (κ * M ^ 2 / 2)
  have hΘ : 0 ≤ Θ := (exp_pos _).le
  obtain ⟨K, hK⟩ := exists_nat_gt (max (C : ℝ) (max 13 (2 * Θ)))
  have hCK : C ≤ K := by exact_mod_cast (le_max_left (C : ℝ) (max 13 (2 * Θ))).trans hK.le
  have h13K : 13 ≤ K := by
    have hh : (13 : ℝ) ≤ K := (le_max_left 13 (2 * Θ)).trans
      ((le_max_right (C : ℝ) (max 13 (2 * Θ))).trans hK.le)
    exact_mod_cast hh
  have hΘK : 2 * Θ ≤ K := (le_max_right 13 (2 * Θ)).trans
    ((le_max_right (C : ℝ) (max 13 (2 * Θ))).trans hK.le)
  refine ⟨K, h13K, ?_⟩
  filter_upwards [critical_linear_domain_nat M θ hM (by linarith),
    critical_deep_absorption_nat M θ hM hθ hquarter hsmall, eventually_ge_atTop 3]
    with g hlin habs hg
  intro n h₀ a₀ k R hk hstable hn htg
  let m := carrierComplexity h₀ a₀ k
  let t := carrierOrder h₀ a₀ k R
  let N := ambientFactorialIndex g n
  let J := ⌊(N : ℝ) / (64 * (n + 1 : ℝ))⌋₊
  have hm : 1 ≤ m := by dsimp [m, carrierComplexity]; omega
  have ht : 2 ≤ t := by dsimp [t, carrierOrder]; omega
  have hkt : k ≤ t + 1 := by dsimp [t, carrierOrder, carrierComplexity]; omega
  have hdomain := rawTailDomain_of_linear g n m R hg hm (hlin n t hn htg)
  have hnorm := critical_volume_normalization κ M hκ hM (by omega : 0 < g) hn
  obtain ⟨hchoose, hp⟩ := hraw g n h₀ a₀ k R J Θ hg hk hstable hdomain hnorm.1 hnorm.2
  have habs : criticalDeepExponent g (n + 1) t ≤
      (N : ℝ) * log (64 * (n + 1 : ℝ)) / (128 * (n + 1 : ℝ)) := by
    apply (habs n t (by omega) hn htg).le.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdomain.2.1)
      (critical_log_pos (by norm_num : (1 : ℝ) ≤ n + 1)).le
  let A : ℝ := 2 * Θ * ((C * t : ℕ) : ℝ) ^ (8 * t) /
      (g : ℝ) ^ (R + 1) * (n + 1 : ℝ) ^ (R + 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hall : ∀ p : CarrierPattern k, patternTail G p g n h₀ a₀ R ≤ A := by
    intro p
    obtain ⟨hnear, hdeep, hcost⟩ := hp p
    have hr := critical_deep_ratio (by omega : 0 < g) hcost habs hchoose
    exact patternTail_critical_bound G g n h₀ a₀ k R J C Θ p (by omega) hC ht hΘ
      hnear hdeep hr
  unfold complementaryVolumeTail
  calc
    _ ≤ ∑ _p : CarrierPattern k, A := sum_le_sum (fun p _ => hall p)
    _ = (Fintype.card (CarrierPattern k) : ℝ) * A := by simp
    _ ≤ ((4 * t : ℕ) : ℝ) ^ (4 * t) * A := by
      apply mul_le_mul_of_nonneg_right _ hA
      exact_mod_cast huang_classical_pattern_count k t ht hkt
    _ = (((4 * t : ℕ) : ℝ) ^ (4 * t) * (2 * Θ) *
        ((C * t : ℕ) : ℝ) ^ (8 * t)) /
        (g : ℝ) ^ (R + 1) * (n + 1 : ℝ) ^ (R + 2) := by dsimp [A]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact critical_graded_prefactor Θ C K t hΘ hCK (by omega) h13K hΘK ht

end WP.V5.Spectral
