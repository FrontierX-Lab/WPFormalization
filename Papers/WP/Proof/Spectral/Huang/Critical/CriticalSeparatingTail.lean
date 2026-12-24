import Papers.WP.Proof.Spectral.Huang.Adapters.ProvedSeparatingRaw
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalBoundaryTails

noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Spectral
open WP.External Real Finset Filter
open scoped Topology

lemma separating_deep_ratio {g n r N J : ℕ} (hg : 0 < g)
    (hcost : (r : ℝ) * log g + log (g + 1 : ℝ) + (n : ℝ) * log 2 ≤
      criticalDeepExponent g (n + 1) r)
    (habsorb : criticalDeepExponent g (n + 1) r ≤
      (N : ℝ) * log (64 * (n + 1 : ℝ)) / (128 * (n + 1 : ℝ)))
    (hchoose : exp ((N : ℝ) * log (64 * (n + 1 : ℝ)) / (128 * (n + 1 : ℝ))) ≤
      (Nat.choose N J : ℝ)) :
    (g + 1 : ℝ) * 2 ^ n / (Nat.choose N J : ℝ) ≤ 1 / (g : ℝ) ^ r := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hc0 : (0 : ℝ) < (Nat.choose N J : ℝ) := (exp_pos _).trans_le hchoose
  have heq : exp ((r : ℝ) * log g + log (g + 1 : ℝ) + (n : ℝ) * log 2) =
      (g : ℝ) ^ r * (g + 1 : ℝ) * 2 ^ n := by
    rw [exp_add, exp_add, exp_log_power (g : ℝ) hg0 r,
      exp_log (by positivity : (0 : ℝ) < g + 1), exp_log_power 2 (by norm_num) n]
  have hb := (exp_le_exp.mpr (hcost.trans habsorb)).trans hchoose
  rw [heq] at hb
  apply (div_le_div_iff₀ hc0 (pow_pos hg0 r)).mpr
  nlinarith

lemma separating_graded_prefactor (B Θ : ℝ) (K r : ℕ)
    (hB : 0 ≤ B) (hΘ : 0 ≤ Θ) (hK : 2 ≤ K) (hcoef : 13 * B * Θ ≤ K) (hr : 1 ≤ r) :
    12 * B * Θ * (r.factorial : ℝ) + B * Θ ≤ ((K * r : ℕ) : ℝ) ^ (K * r) := by
  let A : ℝ := (K * r : ℕ)
  have hA : 1 ≤ A := by dsimp [A]; exact_mod_cast (show 1 ≤ K * r by nlinarith)
  have hf : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hfac : (r.factorial : ℝ) ≤ A ^ r := by
    have hh : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
    apply hh.trans
    dsimp [A]
    gcongr
    exact_mod_cast (show r ≤ K * r by nlinarith)
  have hconstant : 13 * B * Θ ≤ A ^ r := by
    calc
      _ ≤ (K : ℝ) := hcoef
      _ ≤ A := by dsimp [A]; exact_mod_cast (show K ≤ K * r by nlinarith)
      _ ≤ _ := le_self_pow₀ hA (by omega)
  calc
    _ ≤ (13 * B * Θ) * (r.factorial : ℝ) := by nlinarith [mul_nonneg hB hΘ]
    _ ≤ A ^ r * A ^ r := mul_le_mul hconstant hfac (by positivity) (by positivity)
    _ = A ^ (2 * r) := by rw [← pow_add]; congr 1; omega
    _ ≤ _ := pow_le_pow_right₀ hA (Nat.mul_le_mul_right r hK)

/-- The actual ordered separating tail on the full bounded critical envelope.
Both orientations of a central tie remain in the finite sum. -/
theorem critical_ordered_separating_tail_zero {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (M θ : ℝ) (hM : 0 < M) (hθ : 0 < θ)
    (hquarter : θ < 1 / 4) (hsmall : θ < 1 / (512 * M ^ 2)) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ᶠ g : ℕ in atTop, ∀ n r : ℕ, 1 ≤ r →
      (n + 1 : ℝ) ≤ M * sqrt g → (r : ℝ) ≤ (g : ℝ) ^ θ →
      orderedSeparatingTail G g n r 0 ≤
        ((K * r : ℕ) : ℝ) ^ (K * r) / (g : ℝ) ^ r * (n + 1 : ℝ) ^ (r + 1) := by
  obtain ⟨κ, hκ, B, hB, hraw⟩ := huang_classical_separating_raw G
  let Θ : ℝ := exp (κ * M ^ 2 / 2)
  have hΘ : 0 ≤ Θ := (exp_pos _).le
  obtain ⟨K, hK⟩ := exists_nat_gt (max 2 (13 * B * Θ))
  have hK2 : 2 ≤ K := by exact_mod_cast (le_max_left (2 : ℝ) (13 * B * Θ)).trans hK.le
  have hcoef : 13 * B * Θ ≤ K := (le_max_right 2 _).trans hK.le
  refine ⟨K, hK2, ?_⟩
  filter_upwards [critical_linear_domain_nat (2 * M) θ (by positivity) (by linarith),
    critical_deep_absorption_nat M θ hM hθ hquarter hsmall, eventually_ge_atTop 3]
    with g hlin habs hg
  intro n r hr hn hrg
  let N := ambientFactorialIndex g n
  let J := ⌊(N : ℝ) / (64 * (n + 1 : ℝ))⌋₊
  have hlinear : 128 * ((r - 1) + 1 + 1) * (n + 1) ≤ g := by
    calc
      _ ≤ 128 * (2 * r) * (n + 1) := by gcongr; omega
      _ = 128 * r * ((2 * n + 1) + 1) := by ring
      _ ≤ g := hlin (2 * n + 1) r (by push_cast; nlinarith) hrg
  have hdomain := rawTailDomain_of_linear g n 1 (r - 1) hg (by omega) hlinear
  have hnorm := critical_volume_normalization κ M hκ hM (by omega : 0 < g) hn
  obtain ⟨hnear, hdeep, hchoose, hcost⟩ := hraw g n r J Θ hg hr hdomain hnorm.1 hnorm.2
  have hF : criticalDeepExponent g (n + 1) r ≤
      (N : ℝ) * log (64 * (n + 1 : ℝ)) / (128 * (n + 1 : ℝ)) := by
    apply (habs n r hr hn hrg).le.trans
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

lemma separatingWeight_boundary_upper {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) {g n : ℕ}
    (q : SeparatingAllocation g n) (x : ℝ) (hx : 0 ≤ x) :
    separatingWeight G q x ≤ separatingWeight G q 0 * exp x := by
  have hz (a : ℕ) : Fin.append (fun _ : Fin a => (0 : ℝ)) (fun _ : Fin 1 => 0) =
      (fun _ : Fin (a + 1) => 0) := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp
    · intro j; simp
  have hleft := actual_stable_boundary_upper G q.val.1 (q.val.2 + 1)
    (by have hh := q.property.1; unfold WP.Stable; omega) (by omega)
    (Fin.append (fun _ => 0) (fun _ : Fin 1 => x))
    (by intro i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [hx])
  have hright := actual_stable_boundary_upper G (g - q.val.1) (n - q.val.2 + 1)
    (by have hh := q.property.2; unfold WP.Stable; omega) (by omega)
    (Fin.append (fun _ => 0) (fun _ : Fin 1 => x))
    (by intro i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [hx])
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, sum_const_zero, Fin.sum_univ_one,
    zero_add] at hleft hright
  have hprod := mul_le_mul hleft hright
    (show 0 ≤ wpVolume G (g - q.val.1) (n - q.val.2 + 1)
      (Fin.append (fun _ => 0) (fun _ : Fin 1 => x)) by unfold wpVolume; positivity)
    (show 0 ≤ cuspVolume G q.val.1 (q.val.2 + 1) * exp (x / 2) by
      unfold cuspVolume wpVolume; positivity)
  have he : exp (x / 2) * exp (x / 2) = exp x := by rw [← exp_add]; congr 1; ring
  unfold separatingWeight
  simp only [hz]
  change _ ≤ (Nat.choose n q.val.2 : ℝ) *
    (cuspVolume G q.val.1 (q.val.2 + 1) *
      cuspVolume G (g - q.val.1) (n - q.val.2 + 1)) / cuspVolume G g n * exp x
  have hh := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ Nat.choose n q.val.2))
    (by unfold cuspVolume wpVolume; positivity : 0 ≤ cuspVolume G g n)
  calc
    _ ≤ _ := hh
    _ = _ := by rw [show cuspVolume G q.val.1 (q.val.2 + 1) * exp (x / 2) *
        (cuspVolume G (g - q.val.1) (n - q.val.2 + 1) * exp (x / 2)) =
        (cuspVolume G q.val.1 (q.val.2 + 1) * cuspVolume G (g - q.val.1) (n - q.val.2 + 1)) *
          (exp (x / 2) * exp (x / 2)) by ring, he]; ring

lemma orderedSeparatingTail_boundary_upper {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (g n r : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    orderedSeparatingTail G g n r x ≤ orderedSeparatingTail G g n r 0 * exp x := by
  unfold orderedSeparatingTail
  rw [sum_mul]
  apply sum_le_sum
  intro q _
  by_cases hq : r ≤ separatingDeficit q
  · simpa [hq] using separatingWeight_boundary_upper G q x hx
  · simp [hq]

theorem critical_ordered_separating_tail {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (M θ : ℝ) (hM : 0 < M) (hθ : 0 < θ)
    (hquarter : θ < 1 / 4) (hsmall : θ < 1 / (512 * M ^ 2)) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ᶠ g : ℕ in atTop, ∀ n r : ℕ, 1 ≤ r →
      (n + 1 : ℝ) ≤ M * sqrt g → (r : ℝ) ≤ (g : ℝ) ^ θ →
      ∀ x : ℝ, 0 ≤ x → orderedSeparatingTail G g n r x ≤
        ((K * r : ℕ) : ℝ) ^ (K * r) / (g : ℝ) ^ r *
          (n + 1 : ℝ) ^ (r + 1) * exp x := by
  obtain ⟨K, hK, hevent⟩ := critical_ordered_separating_tail_zero G M θ hM hθ hquarter hsmall
  refine ⟨K, hK, ?_⟩
  filter_upwards [hevent] with g hg
  intro n r hr hn hrg x hx
  exact (orderedSeparatingTail_boundary_upper G g n r x hx).trans
    (mul_le_mul_of_nonneg_right (hg n r hr hn hrg) (exp_pos _).le)

end WP.V5.Spectral
