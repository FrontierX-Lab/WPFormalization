import Papers.WP.Proof.Spectral.Huang.LeadingVolume.UniformBoundaryFirstRemainder
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.UniformScalarFirstRemainder

/-! The true zeroth truncation of Huang's shifted volume estimate, with the
original genus threshold and the original inverse-limit coefficient. -/
noncomputable section
universe u v
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.External WP.V5.Spectral.RetainedProof Finset

theorem local_shifted_volume_classical_order_zero {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ (H δ n z ℓ : ℕ) (x : Fin ℓ → ℝ),
      1 ≤ δ → 1 ≤ z + ℓ → z + ℓ + δ = n + 2 * H → (∀ i, 0 ≤ x i) →
      let L := H + δ + 1
      (∀ g : ℕ, (((c * L : ℕ) : ℝ)^c * ((n : ℝ) + 1) ≤ g) →
        |localShiftedRatio G n H z ℓ x g -
          ((8 * Real.pi^2)^δ * (g : ℝ)^δ)⁻¹ * localShiftedCoefficient G n H δ z ℓ x 0| ≤
          (1 / (g : ℝ)^(δ + 1)) * ((n : ℝ) + 1) * ((c * L : ℕ) : ℝ)^c *
            (1 + ∑ i, x i)^2 * Real.exp ((∑ i, x i) / 2)) ∧
      |localShiftedCoefficient G n H δ z ℓ x 0| ≤ Real.exp ((∑ i, x i) / 2) := by
  obtain ⟨A, hA, hScalar⟩ := local_shifted_linear_scalar_error G
  obtain ⟨η, B, hη, hB, hBoundary⟩ := wpVolume_linear_boundary_first_remainder G
  obtain ⟨c, hc⟩ := exists_nat_gt (8 * A + 4 * B + 4 / η + 8)
  have hηinv : 0 < 4 / η := by positivity
  have hc2 : 2 ≤ c := by exact_mod_cast (show (2 : ℝ) ≤ c by linarith)
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc2
  refine ⟨c, hc2, ?_⟩
  intro H δ n z ℓ x hδ hp hDim hx
  let L := H + δ + 1
  let p := z + ℓ
  let N : ℝ := (n : ℝ) + 1
  let W := (1 + ∑ i, x i)^2
  let E := Real.exp ((∑ i, x i) / 2)
  let Φ := ∏ i, boundaryFactor 0 (x i)
  let X := ((c * L : ℕ) : ℝ)^c
  have hzero := local_shifted_leading_coefficient G n H δ z ℓ x hp hDim hx
  have hPhi0 : 0 ≤ Φ := prod_nonneg fun i _ => (boundaryFactor_pos 0 (x i)).le
  have hPhiE : Φ ≤ E := boundaryFactor_zero_product_le_exp ℓ x hx
  refine ⟨?_, ?_⟩
  · intro g hg
    change X * N ≤ (g : ℝ) at hg
    have hL : 2 ≤ L := by unfold L; omega
    have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have hN : 1 ≤ N := by unfold N; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hSquare : (c : ℝ) * (L : ℝ)^2 ≤ X := by
      unfold X
      push_cast
      have hcL : (1 : ℝ) ≤ (c : ℝ) * (L : ℝ) := by nlinarith
      have hc' : (c : ℝ) ≤ (c : ℝ)^2 := by
        nlinarith only [mul_nonneg (show 0 ≤ (c : ℝ) - 1 by linarith)
          (Nat.cast_nonneg (α := ℝ) c)]
      calc
        _ ≤ (c : ℝ)^2 * (L : ℝ)^2 := mul_le_mul_of_nonneg_right hc' (sq_nonneg _)
        _ = ((c : ℝ) * (L : ℝ))^2 := by ring
        _ ≤ _ := pow_le_pow_right₀ hcL hc2
    have hgLarge : 2 * H + 4 ≤ g := by
      have hHL : (H : ℝ) + 2 ≤ L := by
        exact_mod_cast (show H + 2 ≤ L by unfold L; omega)
      have hLc : 2 * (L : ℝ) ≤ (c : ℝ) * (L : ℝ)^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right hcR (sq_nonneg (L : ℝ)),
          mul_nonneg (show 0 ≤ (L : ℝ) - 1 by linarith) (show 0 ≤ (L : ℝ) by positivity)]
      have hXn : X ≤ X * N := le_mul_of_one_le_right (by unfold X; positivity) hN
      exact_mod_cast (show (2 : ℝ) * H + 4 ≤ (g : ℝ) by
        linarith only [hHL, hLc.trans (hSquare.trans (hXn.trans hg))])
    let T := g - H
    have hT : 2 ≤ T := by unfold T; omega
    have hT0 : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    have hg0 : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
    have hHalf : (g : ℝ) ≤ 2 * (T : ℝ) := by
      exact_mod_cast (show g ≤ 2 * T by unfold T; omega)
    have hHN : (n : ℝ) + 2 * H + 1 ≤ 2 * (L : ℝ) * N := by
      have hH : (H : ℝ) + 1 ≤ L := by exact_mod_cast (show H + 1 ≤ L by unfold L; omega)
      unfold N
      nlinarith only [hH, hLR,
        mul_nonneg (show 0 ≤ (L : ℝ) - 1 by linarith) (Nat.cast_nonneg (α := ℝ) n)]
    have hHD : (H : ℝ) + 2 * δ + 1 ≤ 2 * (L : ℝ) := by
      exact_mod_cast (show H + 2 * δ + 1 ≤ 2 * L by unfold L; omega)
    have hSize : ((H : ℝ) + 2 * δ + 1) * ((n : ℝ) + 2 * H + 1) ≤
        4 * (L : ℝ)^2 * N := by
      exact (mul_le_mul hHD hHN (by positivity) (by positivity)).trans_eq (by ring)
    have hP : (p : ℝ) + 1 ≤ 2 * (L : ℝ) * N := by
      apply le_trans _ hHN
      have h' : (p : ℝ) ≤ ((n + 2 * H : ℕ) : ℝ) := by
        exact_mod_cast (show p ≤ n + 2 * H by unfold p; omega)
      push_cast at h'
      linarith
    have hA4 : 4 * A ≤ (c : ℝ) := by linarith
    have hXscale : (4 / η) * (L : ℝ) ≤ X := by
      have hI : 4 / η ≤ (c : ℝ) := by linarith
      have hLsq : (L : ℝ) ≤ (L : ℝ)^2 := by
        nlinarith only [mul_nonneg (show 0 ≤ (L : ℝ) - 1 by linarith)
          (show 0 ≤ (L : ℝ) by positivity)]
      exact (mul_le_mul hI hLsq (Nat.cast_nonneg _) (by positivity)).trans hSquare
    have hPWin : (p : ℝ) ≤ η * (T : ℝ) := by
      have h := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hXscale (by linarith : 0 ≤ N)).trans (hg.trans hHalf)) hη.le
      have h' : η * ((4 / η) * (L : ℝ) * N) = 4 * (L : ℝ) * N := by
        field_simp [hη.ne']
      rw [h'] at h
      nlinarith only [h, hP]
    let F := (8 * Real.pi^2)^δ * (g : ℝ)^δ *
      (cuspVolume G T p / cuspVolume G g n)
    let len := carrierBoundaryLengths z x
    let D := wpVolume G T p len / cuspVolume G T p
    have hF : |F - 1| ≤ 8 * A * (L : ℝ)^2 * N / (g : ℝ) := by
      have hTh : A * ((H : ℝ) + 2 * δ + 1) * ((n : ℝ) + 2 * H + 1) ≤ (g : ℝ) := by
        calc
          _ ≤ A * (4 * (L : ℝ)^2 * N) := by
            convert mul_le_mul_of_nonneg_left hSize (by linarith : 0 ≤ A) using 1 <;> ring
          _ ≤ ((c : ℝ) * (L : ℝ)^2) * N := by
            have h := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hA4 (sq_nonneg (L : ℝ))) (by linarith : 0 ≤ N)
            convert h using 1 <;> ring
          _ ≤ _ := (mul_le_mul_of_nonneg_right hSquare (by linarith)).trans hg
      apply (hScalar g n H p δ hDim hgLarge hTh).trans
      apply div_le_div_of_nonneg_right _ hg0.le
      convert mul_le_mul_of_nonneg_left hSize (by linarith : 0 ≤ 2 * A) using 1 <;> ring
    have hLen : ∀ i, 0 ≤ len i := by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [len, carrierBoundaryLengths]
      · simpa only [len, carrierBoundaryLengths, Fin.append_right] using hx j
    have hSum : (∑ i, len i) = ∑ i, x i := by
      rw [Fin.sum_univ_add]
      simp only [len, carrierBoundaryLengths, Fin.append_left, Fin.append_right, sum_const_zero, zero_add]
    have hProf : (∏ i, boundaryFactor 0 (len i)) = Φ :=
      carrier_boundary_profile_product z ℓ x
    have hD : |D - Φ| ≤ (4 * B * (L : ℝ) * N / (g : ℝ)) * W * E := by
      have hw := hBoundary T p hT hp hPWin len hLen
      rw [hProf, hSum] at hw
      apply hw.trans
      have hRate : B * ((p : ℝ) + 1) / (T : ℝ) ≤ 4 * B * (L : ℝ) * N / (g : ℝ) := by
        apply (div_le_div_iff₀ hT0 hg0).mpr
        have hp' := mul_le_mul_of_nonneg_left hP hB.le
        have h' := mul_le_mul hp' hHalf hg0.le (by positivity)
        convert h' using 1 <;> ring
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRate
        (sq_nonneg _)) (Real.exp_pos _).le
    have hD0 : 0 ≤ D := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hDLe : D ≤ Φ := by
      have hs : Stable T p := by unfold Stable; omega
      have hv := cuspVolume_pos_large_genus G T p hT
      apply (div_le_iff₀ hv).mpr
      rw [Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ hs hLen,
        Geometry.cuspVolume_eq_volumeModel P G _ _ hs, ← hProf]
      simpa only [mul_comm] using Critical.cut_boundaryVolumeModel_envelope P T p hp hs len
    have hScale : 0 < (8 * Real.pi^2)^δ * (g : ℝ)^δ := by positivity
    have hFD : (8 * Real.pi^2)^δ * (g : ℝ)^δ * localShiftedRatio G n H z ℓ x g = F * D := by
      change (8 * Real.pi^2)^δ * (g : ℝ)^δ * (wpVolume G T p len / cuspVolume G g n) = _
      unfold F D
      have h := div_mul_div_cancel₀ (a := wpVolume G T p len) (c := cuspVolume G g n)
        (cuspVolume_pos_large_genus G T p hT).ne'
      rw [← h]
      ring
    have hSX : 0 ≤ ∑ i, x i := sum_nonneg fun i _ => hx i
    have hW1 : 1 ≤ W := by
      unfold W
      nlinarith only [hSX, sq_nonneg (∑ i, x i)]
    have hW0 : 0 ≤ W := by unfold W; positivity
    have hEF : |(F - 1) * D| ≤ (8 * A * (L : ℝ)^2 * N / (g : ℝ)) * W * E := by
      rw [abs_mul, abs_of_nonneg hD0]
      refine (mul_le_mul hF (hDLe.trans hPhiE) hD0 (by positivity)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hW1) (by positivity)
    have hBudget : 8 * A * (L : ℝ)^2 + 4 * B * (L : ℝ) ≤ X := by
      have hl : (L : ℝ) ≤ (L : ℝ)^2 := by
        nlinarith only [mul_nonneg (show 0 ≤ (L : ℝ) - 1 by linarith)
          (show 0 ≤ (L : ℝ) by positivity)]
      have hBl := mul_le_mul_of_nonneg_left hl (show 0 ≤ 4 * B by positivity)
      have hBc : 8 * A + 4 * B ≤ (c : ℝ) := by linarith
      have hBcl := mul_le_mul_of_nonneg_right hBc (sq_nonneg (L : ℝ))
      exact (show 8 * A * (L : ℝ)^2 + 4 * B * (L : ℝ) ≤ (c : ℝ) * (L : ℝ)^2 by
        nlinarith only [hBl, hBcl]).trans hSquare
    have hNormalized : |F * D - Φ| ≤ (X * N / (g : ℝ)) * W * E := by
      rw [show F * D - Φ = (F - 1) * D + (D - Φ) by ring]
      refine ((abs_add_le _ _).trans (add_le_add hEF hD)).trans ?_
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBudget (by linarith : 0 ≤ N)) hg0.le)
        hW0) (show 0 ≤ E by unfold E; positivity)
      convert h using 1 <;> ring
    rw [hzero]
    change |localShiftedRatio G n H z ℓ x g - ((8 * Real.pi^2)^δ * (g : ℝ)^δ)⁻¹ * Φ| ≤
      (1 / (g : ℝ)^(δ + 1)) * N * X * W * E
    have h1 : |localShiftedRatio G n H z ℓ x g - ((8 * Real.pi^2)^δ * (g : ℝ)^δ)⁻¹ * Φ| =
        |F * D - Φ| / ((8 * Real.pi^2)^δ * (g : ℝ)^δ) := by
      rw [← hFD]
      let Q := (8 * Real.pi^2)^δ * (g : ℝ)^δ
      let r := localShiftedRatio G n H z ℓ x g
      change |r - Q⁻¹ * Φ| = |Q * r - Φ| / Q
      have he : (Q * r - Φ) / Q = r - Q⁻¹ * Φ := by
        have hQ : Q ≠ 0 := hScale.ne'
        field_simp [hQ]
      rw [← he, abs_div, abs_of_pos hScale]
    rw [h1]
    apply (div_le_div_of_nonneg_right hNormalized hScale.le).trans
    have hPi : 1 ≤ 8 * Real.pi^2 := by nlinarith [Real.pi_gt_three]
    have hPiPow : 1 ≤ (8 * Real.pi^2)^δ := one_le_pow₀ hPi
    have hPowBound : (g : ℝ)^δ ≤ (8 * Real.pi^2)^δ * (g : ℝ)^δ :=
      le_mul_of_one_le_left (by positivity) hPiPow
    refine (div_le_div_of_nonneg_left (by positivity) (pow_pos hg0 δ) hPowBound).trans_eq ?_
    rw [pow_succ]
    field_simp [hg0.ne']
  · rw [hzero, abs_of_nonneg hPhi0]
    exact hPhiE

end WP.V5.Spectral.LeadingPantsVolumeProof
