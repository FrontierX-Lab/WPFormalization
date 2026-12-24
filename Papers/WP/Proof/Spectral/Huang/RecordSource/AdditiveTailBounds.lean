import Papers.WP.Proof.Spectral.Huang.RecordSource.AdditiveTailAbsorption
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalSeparatingTail

noncomputable section
set_option autoImplicit false
universe u v

namespace WP.V5.Spectral
open WP.External Real Finset

/-- Both elementary genus requirements for the raw tails hold throughout the
same additive domain used in the uniform logarithmic absorption. -/
private theorem additive_tail_genus_bounds (g n t : ℕ) (ht : 1 ≤ t)
    (hgen : 16777216 * (n + 1 : ℝ) * ((n + 1 : ℝ) + (t : ℝ) ^ 2) ≤ g) :
    256 * t * (n + 1) ≤ g ∧ (n + 1 : ℝ) ≤ sqrt g := by
  let s := (n + 1 : ℝ)
  have hs : 1 ≤ s := by dsimp [s]; have h := Nat.cast_nonneg (α := ℝ) n; linarith
  have hs0 : 0 ≤ s := by linarith
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hsquare : (t : ℝ) ≤ (t : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (sub_nonneg.mpr ht1)]
  have hg0 : 0 ≤ (g : ℝ) := Nat.cast_nonneg _
  change 16777216 * s * (s + (t : ℝ) ^ 2) ≤ g at hgen
  have hFirst : 256 * (t : ℝ) * s ≤ g := by
    have hFactor : 256 * (t : ℝ) ≤ 16777216 * (s + (t : ℝ) ^ 2) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hFactor hs0]
  have hSecond : s ^ 2 ≤ g := by
    have hFactor : s ≤ 16777216 * (s + (t : ℝ) ^ 2) := by linarith [sq_nonneg (t : ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left hFactor hs0]
  refine ⟨by dsimp [s] at hFirst; exact_mod_cast hFirst, ?_⟩
  exact (sq_le_sq₀ hs0 (sqrt_nonneg g)).mp (hSecond.trans_eq (sq_sqrt hg0).symm)

/-- Huang (4.17) on the actual complementary-volume tail with its additive
threshold and explicit cusp power. -/
theorem additive_complementary_volume_tail {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ K : ℕ, 13 ≤ K ∧
      ∀ g n h₀ a₀ k R : ℕ, 3 ≤ g → 1 ≤ k →
        3 ≤ 2 * h₀ + a₀ + k →
        16777216 * (n + 1 : ℝ) * ((n + 1 : ℝ) + (carrierOrder h₀ a₀ k R : ℝ) ^ 2) ≤ g →
        complementaryVolumeTail G g n h₀ a₀ k R ≤
          ((K * carrierOrder h₀ a₀ k R : ℕ) : ℝ) ^ (K * carrierOrder h₀ a₀ k R) /
            (g : ℝ) ^ (R + 1) * (n + 1 : ℝ) ^ (R + 2) := by
  obtain ⟨κ, hκ, C, hC, hraw⟩ := huang_classical_raw_tail_bounds G
  let Θ : ℝ := exp (κ * (1 : ℝ) ^ 2 / 2)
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
  intro g n h₀ a₀ k R hg hk hstable hgen
  let m := carrierComplexity h₀ a₀ k
  let t := carrierOrder h₀ a₀ k R
  let N := ambientFactorialIndex g n
  let J := ⌊(N : ℝ) / (64 * (n + 1 : ℝ))⌋₊
  have hm : 1 ≤ m := by dsimp [m, carrierComplexity]; omega
  have ht : 2 ≤ t := by dsimp [t, carrierOrder]; omega
  have hkt : k ≤ t + 1 := by dsimp [t, carrierOrder, carrierComplexity]; omega
  obtain ⟨hl, hs⟩ := additive_tail_genus_bounds g n t (by omega) hgen
  have hlin : 128 * (R + m + 1) * (n + 1) ≤ g := by
    have hh : 128 * t ≤ 256 * t := by omega
    exact (Nat.mul_le_mul_right (n + 1) hh).trans hl
  have hdomain := rawTailDomain_of_linear g n m R hg hm hlin
  have hnorm := critical_volume_normalization κ 1 hκ (by norm_num) (by omega : 0 < g)
    (by simpa only [one_mul] using hs)
  obtain ⟨hchoose, hp⟩ := hraw g n h₀ a₀ k R J Θ hg hk hstable hdomain hnorm.1 hnorm.2
  have habs : criticalDeepExponent g (n + 1) t ≤
      (N : ℝ) * log (64 * (n + 1 : ℝ)) / (128 * (n + 1 : ℝ)) := by
    apply (criticalDeepExponent_le_additive g (n + 1) t (by norm_num)
      (by exact_mod_cast (show 1 ≤ t by omega)) hgen).trans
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


/-- Huang (4.18) on the actual ordered separating zero-boundary tail. -/
theorem additive_ordered_separating_tail_zero {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ g n r : ℕ, 3 ≤ g → 1 ≤ r →
      16777216 * (n + 1 : ℝ) * ((n + 1 : ℝ) + (r : ℝ) ^ 2) ≤ g →
      orderedSeparatingTail G g n r 0 ≤
        ((K * r : ℕ) : ℝ) ^ (K * r) / (g : ℝ) ^ r * (n + 1 : ℝ) ^ (r + 1) := by
  obtain ⟨κ, hκ, B, hB, hraw⟩ := huang_classical_separating_raw G
  let Θ : ℝ := exp (κ * (1 : ℝ) ^ 2 / 2)
  have hΘ : 0 ≤ Θ := (exp_pos _).le
  obtain ⟨K, hK⟩ := exists_nat_gt (max 2 (13 * B * Θ))
  have hK2 : 2 ≤ K := by exact_mod_cast (le_max_left (2 : ℝ) (13 * B * Θ)).trans hK.le
  have hcoef : 13 * B * Θ ≤ K := (le_max_right 2 _).trans hK.le
  refine ⟨K, hK2, ?_⟩
  intro g n r hg hr hgen
  let N := ambientFactorialIndex g n
  let J := ⌊(N : ℝ) / (64 * (n + 1 : ℝ))⌋₊
  obtain ⟨hl, hs⟩ := additive_tail_genus_bounds g n r hr hgen
  have hlinear : 128 * ((r - 1) + 1 + 1) * (n + 1) ≤ g := by
    apply (Nat.mul_le_mul_right (n + 1) ?_).trans hl
    omega
  have hdomain := rawTailDomain_of_linear g n 1 (r - 1) hg (by omega) hlinear
  have hnorm := critical_volume_normalization κ 1 hκ (by norm_num) (by omega : 0 < g)
    (by simpa only [one_mul] using hs)
  obtain ⟨hnear, hdeep, hchoose, hcost⟩ := hraw g n r J Θ hg hr hdomain hnorm.1 hnorm.2
  have hF : criticalDeepExponent g (n + 1) r ≤
      (N : ℝ) * log (64 * (n + 1 : ℝ)) / (128 * (n + 1 : ℝ)) := by
    apply (criticalDeepExponent_le_additive g (n + 1) r (by norm_num)
      (by exact_mod_cast hr) hgen).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdomain.2.1)
      (critical_log_pos (by norm_num : (1 : ℝ) ≤ n + 1)).le
  have hratio := separating_deep_ratio (by omega : 0 < g) hcost hF hchoose
  have hd : separatingDeepTail G g n r J ≤ B * Θ / (g : ℝ) ^ r := by
    calc
      _ ≤ B * Θ * ((g + 1 : ℝ) * 2 ^ n / (Nat.choose N J : ℝ)) := hdeep.trans_eq (by ring)
      _ ≤ B * Θ * (1 / (g : ℝ) ^ r) := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = _ := by ring
  have hs : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (r + 1) := one_le_pow₀ (by norm_num)
  rw [orderedSeparatingTail_split G g n r J]
  calc
    _ ≤ (12 * B * Θ * (r.factorial : ℝ) / (g : ℝ) ^ r * (n + 1 : ℝ) ^ (r + 1)) +
        (B * Θ / (g : ℝ) ^ r * (n + 1 : ℝ) ^ (r + 1)) :=
      add_le_add hnear (hd.trans (le_mul_of_one_le_right (by positivity) hs))
    _ = (12 * B * Θ * (r.factorial : ℝ) + B * Θ) /
        (g : ℝ) ^ r * (n + 1 : ℝ) ^ (r + 1) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact separating_graded_prefactor B Θ K r (by linarith) hΘ hK2 hcoef hr


/-- The complementary boundary tail uses the same actual volume tail and
retains the full physical boundary factor. -/
theorem additive_complementary_boundary_tail {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) : ∃ K : ℕ, 13 ≤ K ∧
      ∀ g n h a k R : ℕ, 3 ≤ g → 1 ≤ k → 3 ≤ 2 * h + a + k →
        16777216 * (n + 1 : ℝ) * ((n + 1 : ℝ) + (carrierOrder h a k R : ℝ) ^ 2) ≤ g →
        ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) →
        complementaryBoundaryTail G g n h a k R x ≤
          (((K * carrierOrder h a k R : ℕ) : ℝ) ^ (K * carrierOrder h a k R) /
            (g : ℝ) ^ (R + 1) * (n + 1 : ℝ) ^ (R + 2)) *
              (1 + ∑ i, x i) ^ k * exp (∑ i, x i) := by
  obtain ⟨K, hK, hvolume⟩ := additive_complementary_volume_tail G
  refine ⟨K, hK, ?_⟩
  intro g n h a k R hg hk hst hgen x hx
  have hh := complementaryBoundaryTail_upper G g n h a k R x hk hst hx
  have hsum : 0 ≤ ∑ i, x i := sum_nonneg (fun i _ => hx i)
  have hlength : 0 ≤ (1 + ∑ i, x i) ^ k * exp (∑ i, x i) := by positivity
  exact hh.trans ((mul_le_mul_of_nonneg_left (hvolume g n h a k R hg hk hst hgen)
    hlength).trans_eq (by ring))

/-- The ordered separating boundary tail under the original additive
hypothesis, including both orientations of a central tie. -/
theorem additive_ordered_separating_tail {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) : ∃ K : ℕ, 2 ≤ K ∧
      ∀ g n r : ℕ, 3 ≤ g → 1 ≤ r →
      16777216 * (n + 1 : ℝ) * ((n + 1 : ℝ) + (r : ℝ) ^ 2) ≤ g →
      ∀ x : ℝ, 0 ≤ x → orderedSeparatingTail G g n r x ≤
        ((K * r : ℕ) : ℝ) ^ (K * r) / (g : ℝ) ^ r *
          (n + 1 : ℝ) ^ (r + 1) * exp x := by
  obtain ⟨K, hK, hzero⟩ := additive_ordered_separating_tail_zero G
  exact ⟨K, hK, fun g n r hg hr hgen x hx =>
    (orderedSeparatingTail_boundary_upper G g n r x hx).trans
      (mul_le_mul_of_nonneg_right (hzero g n r hg hr hgen) (exp_pos _).le)⟩

end WP.V5.Spectral
