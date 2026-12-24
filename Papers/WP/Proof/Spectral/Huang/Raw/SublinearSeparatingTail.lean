import Papers.WP.Proof.Spectral.Huang.Raw.SublinearSeparatingDictionary
import Papers.WP.Proof.Spectral.Huang.Raw.SublinearSeparatingParent
import Papers.WP.Proof.Spectral.Huang.Identification.SeparatingBoundaryEnvelope

/-! The original ordered separating tail in (S.2), including its boundary
factor and unaltered cutoff. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace WP.V5.Spectral.SublinearSeparating

open WP WP.External WP.V5.RootFunctional WP.V5.Spectral.CoefficientIdentification
open WP.V5.Spectral.RawFollowup WP.V5.CoefficientsVolume Finset
open scoped Classical

universe u v

private def separatingTable (g : ℕ) : Finset (Fin 2 → ℕ) :=
  (univ : Finset (Fin (g + 1))).image separatingGenus

private def tableGenusEquiv (g : ℕ) : Fin (g + 1) ≃ separatingTable g where
  toFun h := ⟨separatingGenus h, mem_image_of_mem _ (mem_univ _)⟩
  invFun i := ⟨i.val 0, by
    have hi : i.val ∈ (univ : Finset (Fin (g + 1))).image separatingGenus := i.property
    obtain ⟨h, _, heq⟩ := mem_image.mp hi
    rw [← heq]
    exact h.isLt⟩
  left_inv h := Fin.ext rfl
  right_inv i := by
    apply Subtype.ext
    have hi : i.val ∈ (univ : Finset (Fin (g + 1))).image separatingGenus := i.property
    obtain ⟨h, _, heq⟩ := mem_image.mp hi
    have hh : (⟨i.val 0, by rw [← heq]; exact h.isLt⟩ : Fin (g + 1)) = h := by
      apply Fin.ext
      exact (congrFun heq 0).symm
    change separatingGenus (⟨i.val 0, _⟩ : Fin (g + 1)) = i.val
    rw [hh, heq]

private theorem separating_grade {K : ℝ} {A D r : ℕ}
    (hK : 0 < K) (hA : 1 ≤ A) (hr : 1 ≤ r)
    (hDA : 6 * A ≤ D) (hDK : 2 * K ≤ D) :
    (2 * K) * (((A * (r + 2) : ℕ) : ℝ) ^ (A * (r + 2))) ≤
      (((D * r : ℕ) : ℝ) ^ (D * r)) := by
  have hrt : r + 2 ≤ 3 * r := by omega
  have hAr : 1 ≤ A * r := Nat.mul_pos hA hr
  have hAexp : A * (r + 2) ≤ 3 * (A * r) := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm] using Nat.mul_le_mul_left A hrt
  have hDexp : 6 * (A * r) ≤ D * r := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right r hDA
  have hexp : A * (r + 2) + 1 ≤ D * r := by omega
  have hbase : ((A * (r + 2) : ℕ) : ℝ) ≤ ((D * r : ℕ) : ℝ) := by
    exact_mod_cast (show A * (r + 2) ≤ D * r by omega)
  have hD : D ≤ D * r := Nat.le_mul_of_pos_right D hr
  have hDK' : 2 * K ≤ ((D * r : ℕ) : ℝ) := hDK.trans (by exact_mod_cast hD)
  have hbaseOne : (1 : ℝ) ≤ ((D * r : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ D * r by omega)
  calc
    _ ≤ (((D * r : ℕ) : ℝ) ^ (A * (r + 2))) * ((D * r : ℕ) : ℝ) := by
      rw [mul_comm (2 * K)]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hbase _) hDK'
        (by positivity) (by positivity)
    _ = (((D * r : ℕ) : ℝ) ^ (A * (r + 2) + 1)) := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hbaseOne hexp

/-- The ordered separating estimate (S.2), with the original genus/cusp
allocation, full cutoff, and the exponential factor from the two boundary
components. -/
theorem sublinear_ordered_separating_tail_bound :
    ∃ N D : ℕ, 2 ≤ N ∧ 1 ≤ D ∧
      ∀ (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (g n r : ℕ),
        1 ≤ r → N ≤ n → (D : ℝ) * ((n + r ^ 2 : ℕ) : ℝ) ≤ (g : ℝ) →
        ∀ L : ℝ, 0 ≤ L → orderedSeparatingTail G g n r L ≤
          (((D * r : ℕ) : ℝ) ^ (D * r)) *
            ((n + 1 : ℝ) ^ (r + 1) / (g : ℝ) ^ r) * Real.exp L := by
  classical
  obtain ⟨C₀, N₀, A, hC₀, hN₀, hA, hFixed⟩ := sublinear_fixed_pattern_bound
  obtain ⟨C₁, K, N₁, hC₁, hK, hN₁, hParent⟩ := sublinear_separating_parent_step
  obtain ⟨D, hD⟩ := exists_nat_ge (max (10 * max C₀ C₁) (max (6 * (A : ℝ)) (2 * K)))
  have hD0 : 10 * C₀ ≤ (D : ℝ) := (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans
    ((le_max_left _ _).trans hD)
  have hD1 : C₁ ≤ (D : ℝ) := (calc
    C₁ ≤ 10 * C₁ := by linarith
    _ ≤ 10 * max C₀ C₁ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    _ ≤ D := (le_max_left _ _).trans hD)
  have hDA : 6 * A ≤ D := by
    exact_mod_cast ((le_max_left (6 * (A : ℝ)) (2 * K)).trans ((le_max_right _ _).trans hD))
  have hDK : 2 * K ≤ (D : ℝ) :=
    (le_max_right (6 * (A : ℝ)) (2 * K)).trans ((le_max_right _ _).trans hD)
  have hD4 : (4 : ℝ) ≤ D := by linarith
  refine ⟨max N₀ N₁, D, hN₀.trans (le_max_left _ _),
    by exact_mod_cast (show (1 : ℝ) ≤ D by linarith), ?_⟩
  intro P G g n r hr hn hgen L hL
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_right _ _).trans hn
  have hn2 := hN₀.trans hn₀
  have hnpos : (0 : ℝ) < n := by positivity
  have hncast : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hng : (n : ℝ) ≤ g := calc
    _ ≤ (D : ℝ) * ((n + r ^ 2 : ℕ) : ℝ) := by
      push_cast
      nlinarith only [hD4, hnpos, mul_nonneg (Nat.cast_nonneg D) (sq_nonneg (r : ℝ)),
        mul_nonneg (show 0 ≤ (D : ℝ) - 1 by linarith) hnpos.le]
    _ ≤ _ := hgen
  have hg : 1 ≤ g := by
    exact_mod_cast (show (1 : ℝ) ≤ g by linarith)
  have hgpos : (0 : ℝ) < g := hnpos.trans_le hng
  have hGenParent : C₁ * (n : ℝ) ≤ g := calc
    _ ≤ (D : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hD1 hnpos.le
    _ ≤ (D : ℝ) * ((n + r ^ 2 : ℕ) : ℝ) := by
      gcongr
      exact_mod_cast Nat.le_add_right n (r ^ 2)
    _ ≤ _ := hgen
  have hrt : r + 2 ≤ 3 * r := by omega
  have hgenGrowth : ((n + 1 + (r + 2) ^ 2 : ℕ) : ℝ) ≤ 10 * ((n + r ^ 2 : ℕ) : ℝ) := by
    have hrt' : (r : ℝ) + 2 ≤ 3 * (r : ℝ) := by exact_mod_cast hrt
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (r : ℝ) + 2) hrt' 2
    push_cast
    nlinarith only [hp, hncast, sq_nonneg (r : ℝ)]
  have hGenFixed : C₀ * ((n + 1 + (r + 2) ^ 2 : ℕ) : ℝ) ≤ g := calc
    _ ≤ C₀ * (10 * ((n + r ^ 2 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hgenGrowth (by linarith)
    _ = (10 * C₀) * ((n + r ^ 2 : ℕ) : ℝ) := by ring
    _ ≤ (D : ℝ) * ((n + r ^ 2 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hD0 (by positivity)
    _ ≤ _ := hgen
  let s := separatingTable g
  let e := tableGenusEquiv g
  let data (i : s) := separatingCarrier hg hn2 (e.symm i)
  have hTable := hFixed g (n + 1) 0 1 2 0 2 (r + 1) s (fun _ => 1) data
    (fun _ => rfl) P G (by omega) (by decide) (by omega)
    (by simpa only [Nat.add_assoc] using hGenFixed)
    (fun i j => by
      change separatingGenus (e.symm i) j = i.val j
      exact congrFun (congrArg Subtype.val (e.apply_symm_apply i)) j)
    (fun _ _ => rfl) (fun _ => rfl)
  have hSummation :
      (∑ h : Fin (g + 1), sublinearTailWeight (separatingCarrier hg hn2 h) P G (r + 1)) =
        ∑ i ∈ s.attach, sublinearTailWeight (data i) P G (r + 1) := by
    rw [attach_eq_univ]
    apply Fintype.sum_equiv e
    intro h
    simp only [data, Equiv.symm_apply_apply]
  let Agrade := (((A * (r + 2) : ℕ) : ℝ) ^ (A * (r + 2)))
  have hSum :
      (∑ h : Fin (g + 1), sublinearTailWeight (separatingCarrier hg hn2 h) P G (r + 1)) ≤
        Agrade * ((n + 1 : ℝ) ^ (r + 2) / (g : ℝ) ^ (r + 1)) := by
    rw [hSummation]
    simpa only [Agrade, Nat.cast_add, Nat.cast_one, Nat.zero_mul, Nat.zero_add, Nat.reduceAdd,
      Nat.reduceSub, Nat.add_assoc] using hTable
  have hScaleNonneg : 0 ≤ cuspVolume G g (n + 1) / (((n : ℝ) + 1) * cuspVolume G g n) :=
    div_nonneg (actual_cusp_volume_positive P G g (n + 1) (by unfold Stable; omega) (by omega)).le
      (mul_nonneg (by positivity) (actual_cusp_volume_positive P G g n (by unfold Stable; omega)
        (by omega)).le)
  have hScale := hParent P G g n hn₁ hGenParent
  have hnRatio : ((n : ℝ) + 1) / n ≤ 2 := (div_le_iff₀ hnpos).mpr (by linarith)
  have hZero : orderedSeparatingTail G g n r 0 ≤
      (((D * r : ℕ) : ℝ) ^ (D * r)) * ((n + 1 : ℝ) ^ (r + 1) / (g : ℝ) ^ r) := by
    rw [ordered_separating_carrier_identity P G g n r hg hn2]
    calc
      _ ≤ (cuspVolume G g (n + 1) / (((n : ℝ) + 1) * cuspVolume G g n)) *
          (Agrade * ((n + 1 : ℝ) ^ (r + 2) / (g : ℝ) ^ (r + 1))) :=
        mul_le_mul_of_nonneg_left hSum hScaleNonneg
      _ ≤ (K * ((g : ℝ) / n)) * (Agrade * ((n + 1 : ℝ) ^ (r + 2) / (g : ℝ) ^ (r + 1))) :=
        mul_le_mul_of_nonneg_right hScale (by dsimp [Agrade]; positivity)
      _ = (K * Agrade) * (((n : ℝ) + 1) / n) * ((n + 1 : ℝ) ^ (r + 1) / (g : ℝ) ^ r) := by
        rw [show r + 2 = (r + 1) + 1 by omega, pow_succ (n + 1 : ℝ), pow_succ (g : ℝ)]
        field_simp [hnpos.ne', hgpos.ne']
      _ ≤ (K * Agrade) * 2 * ((n + 1 : ℝ) ^ (r + 1) / (g : ℝ) ^ r) := by
        gcongr
      _ = ((2 * K) * Agrade) * ((n + 1 : ℝ) ^ (r + 1) / (g : ℝ) ^ r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (separating_grade hK hA hr hDA hDK) (by positivity)
  exact (actual_ordered_separating_boundary_upper G g n r L hL).trans
    (mul_le_mul_of_nonneg_right hZero (Real.exp_nonneg L))

end WP.V5.Spectral.SublinearSeparating
