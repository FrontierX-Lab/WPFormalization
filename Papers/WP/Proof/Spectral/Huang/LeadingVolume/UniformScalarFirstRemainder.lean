import Papers.WP.Proof.Spectral.Huang.LeadingVolume.GeneralShiftedLeading
import Papers.WP.Proof.Volumes.ClosedVolumePositivity
import Papers.WP.Proof.Critical.CutBoundaryEnvelope

/-! Uniform order-zero scalar transport across actual handle and cusp shifts. -/
noncomputable section
universe u v
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.External Finset

theorem cuspVolume_pos_large_genus {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (g p : ℕ) (hg : 2 ≤ g) : 0 < cuspVolume G g p := by
  have hs : Stable g p := by unfold Stable; omega
  rw [Geometry.cuspVolume_eq_volumeModel P G _ _ hs]
  by_cases hp : p = 0
  · subst p
    exact WP.V5.Stage1.ShortTight.volumeModel_closed_pos P g hg
  · exact WP.Critical.cut_volumeModel_pos P g p (by omega) hs

private theorem inverse_handle_and_cusp_steps {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ g p : ℕ, C * ((p : ℝ) + 1) ≤ (g : ℝ) →
      |cuspVolume G (g - 1) (p + 2) / cuspVolume G g p - 1| ≤
          C * ((p : ℝ) + 1) / (g : ℝ) ∧
      |8 * Real.pi^2 * (g : ℝ) * cuspVolume G g p / cuspVolume G g (p + 1) - 1| ≤
          C * ((p : ℝ) + 1) / (g : ℝ) := by
  obtain ⟨A, hA, K, hK⟩ := volume_ratios_genus_all_cusps P
  obtain ⟨B, hB, M, hM⟩ := WP.V5.Stage1.ShortZeroDensity.numerical_uniform_cusp_error P
  let D : ℝ := A + 8 + 8 * A + 3 * B + 2
  have hD : 0 < D := by unfold D; positivity
  let C : ℝ := 2 * D + K + M + 4
  have hK0 : 0 ≤ (K : ℝ) := Nat.cast_nonneg _
  have hM0 : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  have h4C : 4 ≤ C := by dsimp [C]; linarith
  have hC : 2 ≤ C := by linarith
  refine ⟨C, hC, ?_⟩
  intro g p hg
  have hP : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
  have hPC : C ≤ C * ((p : ℝ) + 1) := le_mul_of_one_le_right (by linarith) (by linarith)
  have hCg := hPC.trans hg
  have hK' : K ≤ g := by
    exact_mod_cast (show (K : ℝ) ≤ g by dsimp [C] at hCg; linarith [Nat.cast_nonneg (α := ℝ) M])
  have hM' : M ≤ g := by
    exact_mod_cast (show (M : ℝ) ≤ g by dsimp [C] at hCg; linarith [Nat.cast_nonneg (α := ℝ) K])
  have hg3 : 3 ≤ g := by
    exact_mod_cast (show (3 : ℝ) ≤ g by
      dsimp [C] at hCg; linarith [Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) M])
  have hG : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hG1 : 1 ≤ (g : ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
  have h4 : 4 * (p : ℝ) ≤ g := by
    nlinarith only [mul_le_mul_of_nonneg_right h4C (show 0 ≤ (p : ℝ) + 1 by positivity), hg]
  have hs (j : ℕ) : Stable g j := by unfold Stable; omega
  have hs' : Stable (g - 1) (p + 2) := by unfold Stable; omega
  let a := cuspVolume G g p / cuspVolume G (g - 1) (p + 2)
  let l := (p : ℝ) / (g : ℝ)
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have ha : |a / profileB l - 1| ≤ A / (g : ℝ) := by
    unfold a l
    rw [Geometry.cuspVolume_eq_volumeModel P G _ _ (hs _),
      Geometry.cuspVolume_eq_volumeModel P G _ _ hs']
    exact hK g hK' p
  have hb : |profileB l - 1| ≤ 8 * (p : ℝ) / (g : ℝ) := by
    have hl' : 4 * l ≤ 1 := by dsimp [l]; rw [← mul_div_assoc, div_le_one hG]; exact h4
    have hlog : |Real.log (profileB l)| ≤ 4 * l := by
      simpa only [profileB_zero_volume_ratios, Real.log_one, sub_zero, min_eq_right hl, add_zero,
        div_one, abs_of_nonneg hl] using Analysis.volume_profile_B_log_comparison l 0 hl le_rfl
    rw [← Real.exp_log (Analysis.volume_profile_B_pos l hl)]
    apply (Real.abs_exp_sub_one_le (hlog.trans hl')).trans
    convert mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 2) using 1
    dsimp [l]
    ring
  have ha' : |a - 1| ≤ D * ((p : ℝ) + 1) / (g : ℝ) := by
    have h := volume_ratio_error_product_independent _ _ A (8 * (p : ℝ)) g hG1
      hA.le (by positivity) ha hb
    rw [div_mul_cancel₀ _ (Analysis.volume_profile_B_pos l hl).ne'] at h
    apply h.trans
    apply div_le_div_of_nonneg_right _ hG.le
    unfold D
    nlinarith only [hA, hB, hP, mul_nonneg hA.le hP, mul_nonneg hB.le hP,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (mul_nonneg hA.le hP)]
  let b := cuspVolume G g (p + 1) / (8 * Real.pi^2 * (g : ℝ) * cuspVolume G g p)
  have hb' : |b - 1| ≤ D * ((p : ℝ) + 1) / (g : ℝ) := by
    have hpl : l ≤ 1 := (div_le_one hG).mpr (by linarith)
    unfold b
    rw [Geometry.cuspVolume_eq_volumeModel P G g (p + 1) (hs _),
      Geometry.cuspVolume_eq_volumeModel P G g p (hs _)]
    apply (hM g hM' p hpl p le_rfl).trans
    rw [← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ hG.le
    unfold D
    nlinarith only [hA, hB, hP, mul_nonneg hA.le hP, mul_nonneg hB.le hP]
  have hCD : 2 * D ≤ C := by dsimp [C]; linarith
  have hSmall : D * ((p : ℝ) + 1) / (g : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hG).mpr
    nlinarith only [hg, mul_le_mul_of_nonneg_right hCD (show 0 ≤ (p : ℝ) + 1 by positivity)]
  have inv_bound (q : ℝ) (hq : |q - 1| ≤ D * ((p : ℝ) + 1) / (g : ℝ)) :
      |q⁻¹ - 1| ≤ C * ((p : ℝ) + 1) / (g : ℝ) := by
    have h := volume_ratio_error_quotient_independent 1 q 0 (D * ((p : ℝ) + 1)) g
      hG (by simp) hq hSmall
    simp only [zero_add, one_div] at h
    exact h.trans (div_le_div_of_nonneg_right
      (by nlinarith only [mul_le_mul_of_nonneg_right hCD (show 0 ≤ (p : ℝ) + 1 by positivity)])
      hG.le)
  constructor
  · simpa only [a, inv_div] using inv_bound a ha'
  · simpa only [b, inv_div] using inv_bound b hb'

private theorem product_near_one {ι : Type*} (s : Finset ι) (f : ι → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (hSmall : (s.card : ℝ) * ε ≤ 1)
    (hf : ∀ i ∈ s, |f i - 1| ≤ ε) :
    |(∏ i ∈ s, f i) - 1| ≤ 2 * (s.card : ℝ) * ε := by
  have hNorm := s.norm_prod_one_add_sub_one_le (fun i => f i - 1)
  have he (i : ι) : 1 + (f i - 1) = f i := by ring
  simp only [he, Real.norm_eq_abs] at hNorm
  have hSum : ∑ i ∈ s, |f i - 1| ≤ (s.card : ℝ) * ε := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hf
  have hN : 0 ≤ (s.card : ℝ) * ε := by positivity
  have hE := Real.abs_exp_sub_one_le (by rwa [abs_of_nonneg hN])
  rw [abs_of_nonneg hN] at hE
  calc
    _ ≤ Real.exp (∑ i ∈ s, |f i - 1|) - 1 := hNorm
    _ ≤ Real.exp ((s.card : ℝ) * ε) - 1 := sub_le_sub_right (Real.exp_le_exp.mpr hSum) 1
    _ ≤ _ := (le_abs_self _).trans (hE.trans_eq (by ring))

private theorem handle_chain {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (g n H : ℕ) (hg : H + 2 ≤ g) :
    (∏ i ∈ range H, cuspVolume G (g - (i + 1)) (n + 2 * (i + 1)) /
        cuspVolume G (g - i) (n + 2 * i)) =
      cuspVolume G (g - H) (n + 2 * H) / cuspVolume G g n := by
  induction H with
  | zero => simp [(cuspVolume_pos_large_genus G g n (by omega)).ne']
  | succ H ih =>
    rw [prod_range_succ, ih (by omega), mul_comm, div_mul_div_cancel₀
      (cuspVolume_pos_large_genus G (g - H) (n + 2 * H) (by omega)).ne']

private theorem cusp_chain {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (g p δ : ℕ) (hg : 2 ≤ g) :
    (∏ i ∈ range δ, 8 * Real.pi^2 * (g : ℝ) * cuspVolume G g (p + i) /
        cuspVolume G g (p + (i + 1))) =
      (8 * Real.pi^2 * (g : ℝ))^δ * cuspVolume G g p / cuspVolume G g (p + δ) := by
  induction δ with
  | zero => simp [(cuspVolume_pos_large_genus G g p hg).ne']
  | succ δ ih =>
    rw [prod_range_succ, ih, pow_succ]
    field_simp [(cuspVolume_pos_large_genus G g (p + δ) hg).ne',
      (cuspVolume_pos_large_genus G g (p + (δ + 1)) hg).ne']
    ring


/-- Uniform scalar error for every allowed shift, with an explicit threshold
linear in the initial mark count and polynomial in the size of the shift. -/
theorem local_shifted_linear_scalar_error {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ g n H p δ : ℕ, p + δ = n + 2 * H → 2 * H + 4 ≤ g →
      A * ((H : ℝ) + 2 * δ + 1) * ((n : ℝ) + 2 * H + 1) ≤ (g : ℝ) →
      |(8 * Real.pi^2)^δ * (g : ℝ)^δ * (cuspVolume G (g - H) p / cuspVolume G g n) - 1| ≤
        2 * A * ((H : ℝ) + 2 * δ + 1) * ((n : ℝ) + 2 * H + 1) / (g : ℝ) := by
  obtain ⟨C, hC, hStep⟩ := inverse_handle_and_cusp_steps G
  refine ⟨2 * C, by linarith, ?_⟩
  intro g n H p δ hDim hg hThreshold
  let T := g - H
  let N : ℝ := (n : ℝ) + 2 * H + 1
  let m : ℕ := H + δ + δ
  let ε := C * N / (T : ℝ)
  have hT : 2 ≤ T := by dsimp [T]; omega
  have hT0 : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hG0 : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) H]
  have hε : 0 ≤ ε := by dsimp [ε, N]; positivity
  have hGT : (g : ℝ) ≤ 2 * (T : ℝ) := by
    exact_mod_cast (show g ≤ 2 * T by dsimp [T]; omega)
  have hShift : (g : ℝ) = (T : ℝ) + H := by
    exact_mod_cast (show g = T + H by dsimp [T]; omega)
  have hCN : C * N ≤ (T : ℝ) := by
    have hm : 1 ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * C * N by positivity)
    have hTh : 2 * C * ((m : ℝ) + 1) * N ≤ (g : ℝ) := by
      convert hThreshold using 1
      simp only [m, Nat.cast_add, N]
      ring
    nlinarith only [hGT, h, hTh]
  have hSmall : (m : ℝ) * ε ≤ 1 := by
    dsimp [ε]
    rw [← mul_div_assoc, div_le_one hT0]
    have hTh : 2 * C * ((m : ℝ) + 1) * N ≤ (g : ℝ) := by
      convert hThreshold using 1
      simp only [m, Nat.cast_add, N]
      ring
    nlinarith only [hGT, hTh, mul_nonneg (show 0 ≤ C by linarith) (show 0 ≤ N by linarith)]
  let a : Fin H → ℝ := fun i =>
    cuspVolume G (g - (i.val + 1)) (n + 2 * (i.val + 1)) /
      cuspVolume G (g - i.val) (n + 2 * i.val)
  let b : Fin δ → ℝ := fun i =>
    8 * Real.pi^2 * (T : ℝ) * cuspVolume G T (p + i.val) / cuspVolume G T (p + (i.val + 1))
  let s : Fin δ → ℝ := fun _ => (g : ℝ) / (T : ℝ)
  let f := Fin.append (Fin.append a b) s
  have aBound (i : Fin H) : |a i - 1| ≤ ε := by
    have hj : (n : ℝ) + 2 * i.val + 1 ≤ N := by
      dsimp [N]
      have hi : (i.val : ℝ) ≤ H := by exact_mod_cast i.isLt.le
      linarith
    have ht : (T : ℝ) ≤ ((g - i.val : ℕ) : ℝ) := by
      exact_mod_cast (show T ≤ g - i.val by dsimp [T]; omega)
    have hTh : C * (((n + 2 * i.val : ℕ) : ℝ) + 1) ≤ ((g - i.val : ℕ) : ℝ) := by
      push_cast
      exact ((mul_le_mul_of_nonneg_left hj (by linarith)).trans hCN).trans ht
    have h := (hStep (g - i.val) (n + 2 * i.val) hTh).1
    rw [show g - i.val - 1 = g - (i.val + 1) by omega,
      show n + 2 * i.val + 2 = n + 2 * (i.val + 1) by omega] at h
    apply h.trans
    push_cast
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hj (by linarith)) hT0 ht
  have bBound (i : Fin δ) : |b i - 1| ≤ ε := by
    have hj : ((p + i.val : ℕ) : ℝ) + 1 ≤ N := by
      have hh : p + i.val ≤ n + 2 * H := by omega
      have hh' : ((p + i.val : ℕ) : ℝ) ≤ ((n + 2 * H : ℕ) : ℝ) := by exact_mod_cast hh
      push_cast at hh'
      push_cast
      dsimp [N]
      linarith
    have hTh := (mul_le_mul_of_nonneg_left hj (show 0 ≤ C by linarith)).trans hCN
    have h := (hStep T (p + i.val) hTh).2
    rw [show p + i.val + 1 = p + (i.val + 1) by omega] at h
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by linarith)) hT0.le)
  have sBound (i : Fin δ) : |s i - 1| ≤ ε := by
    have hH : 0 ≤ (H : ℝ) := Nat.cast_nonneg _
    change |(g : ℝ) / (T : ℝ) - 1| ≤ _
    rw [hShift, add_div, div_self hT0.ne', add_sub_cancel_left, abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_right _ hT0.le
    dsimp [N]
    nlinarith only [hC, hH, Nat.cast_nonneg (α := ℝ) n,
      mul_nonneg (show 0 ≤ C by linarith) (Nat.cast_nonneg (α := ℝ) n),
      mul_nonneg (show 0 ≤ C - 1 by linarith) hH]
  have hProd := product_near_one (univ : Finset (Fin m)) f ε hε
    (by simpa only [card_univ, Fintype.card_fin] using hSmall) (fun i _ => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
        · simpa only [f, Fin.append_left] using aBound k
        · simpa only [f, Fin.append_left, Fin.append_right] using bBound k
      · simpa only [f, Fin.append_right] using sBound j)
  have hIdentity : (∏ i : Fin m, f i) = (8 * Real.pi^2)^δ * (g : ℝ)^δ *
      (cuspVolume G (g - H) p / cuspVolume G g n) := by
    unfold m f
    rw [Fin.prod_univ_add, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have ha : (∏ i, a i) = cuspVolume G T (n + 2 * H) / cuspVolume G g n := by
      unfold a T
      rw [Fin.prod_univ_eq_prod_range (fun i : ℕ =>
        cuspVolume G (g - (i + 1)) (n + 2 * (i + 1)) / cuspVolume G (g - i) (n + 2 * i)) H]
      exact handle_chain G g n H (by omega)
    have hb : (∏ i, b i) = (8 * Real.pi^2 * (T : ℝ))^δ * cuspVolume G T p /
        cuspVolume G T (p + δ) := by
      unfold b
      rw [Fin.prod_univ_eq_prod_range (fun i : ℕ =>
        8 * Real.pi^2 * (T : ℝ) * cuspVolume G T (p + i) / cuspVolume G T (p + (i + 1))) δ]
      exact cusp_chain G T p δ hT
    have hs : (∏ i, s i) = ((g : ℝ) / (T : ℝ))^δ := by simp only [s, prod_const, card_univ, Fintype.card_fin]
    rw [ha, hb, hs, hDim, mul_pow, div_pow]
    change _ = (8 * Real.pi^2)^δ * (g : ℝ)^δ * (cuspVolume G T p / cuspVolume G g n)
    field_simp [(cuspVolume_pos_large_genus G T (n + 2 * H) hT).ne', hT0.ne',
      (cuspVolume_pos_large_genus G g n (by omega)).ne']
  rw [hIdentity, card_univ, Fintype.card_fin] at hProd
  apply hProd.trans
  have hm : (m : ℝ) ≤ (H : ℝ) + 2 * δ + 1 := by simp only [m, Nat.cast_add]; linarith
  have hscale : C * N / (T : ℝ) ≤ (2 * C * N) / (g : ℝ) := by
    apply (div_le_div_iff₀ hT0 hG0).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hGT (show 0 ≤ C * N by positivity)]
  have h := mul_le_mul (mul_le_mul_of_nonneg_left hm (show 0 ≤ (2 : ℝ) by norm_num))
    hscale hε (by positivity)
  exact h.trans_eq (by unfold N; ring)

end WP.V5.Spectral.LeadingPantsVolumeProof
