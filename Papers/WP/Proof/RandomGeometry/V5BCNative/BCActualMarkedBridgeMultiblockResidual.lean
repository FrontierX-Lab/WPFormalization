import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeMultiblockLaw

/-! The exact residual displacement from the original centered marked block endpoints. -/

noncomputable section

set_option autoImplicit false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Endpoint := EuclideanSpace ℝ (Fin 2)
private abbrev BlockEndpoints (r : ℕ) := PiLp 2 (fun _ : Fin r => Endpoint)

/-- Weighted sum of the original centered coordinates, with the same weight for both marks. -/
def actualMarkedBridgeBlockLinearReadout {r : ℕ} (a : Fin r → ℝ)
    (x : BlockEndpoints r) : ℝ × ℝ :=
  ∑ j, a j • (x j 0, x j 1)

theorem continuous_actualMarkedBridgeBlockLinearReadout {r : ℕ} :
    Continuous (Function.uncurry (actualMarkedBridgeBlockLinearReadout (r := r))) := by
  unfold Function.uncurry actualMarkedBridgeBlockLinearReadout
  apply continuous_finsetSum
  intro j _
  have h := (PiLp.continuous_apply 2 (fun _ : Fin r => Endpoint) j).comp
    (continuous_snd : Continuous (Prod.snd : (Fin r → ℝ) × BlockEndpoints r → BlockEndpoints r))
  exact ((continuous_apply j).comp continuous_fst).smul
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp h).prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp h))

private theorem unscale_first {n : ℕ} (hn : 0 < n) (z : ℤ × ℤ) :
    Real.sqrt (n : ℝ) * (actualMarkedBridgeScaledEndpoint n z).1 = (z.1 : ℝ) := by
  have h := (Real.sqrt_pos.2 (by exact_mod_cast hn : 0 < (n : ℝ))).ne'
  change Real.sqrt (n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * (z.1 : ℝ)) = (z.1 : ℝ)
  rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

private theorem unscale_second {n : ℕ} (hn : 0 < n) (z : ℤ × ℤ) :
    Real.sqrt (n : ℝ) * (actualMarkedBridgeScaledEndpoint n z).2 =
      (z.2 : ℝ) - (n : ℝ) * actualBCMarkedRedMean := by
  have h := (Real.sqrt_pos.2 (by exact_mod_cast hn : 0 < (n : ℝ))).ne'
  change Real.sqrt (n : ℝ) *
    ((Real.sqrt (n : ℝ))⁻¹ * ((z.2 : ℝ) - (n : ℝ) * actualBCMarkedRedMean)) = _
  rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- Centered block coordinates recover the original full residual needed by the final block. -/
theorem actualMarkedBridgeScaledEndpoint_multiblock_residual {r k : ℕ} (l : Fin r → ℕ)
    (hl : ∀ j, 0 < l j) (hk : 0 < k)
    (z : ℤ × ℤ) (x : Fin (∑ j, l j) → ℕ × ℕ) :
    actualMarkedBridgeScaledEndpoint k (z - actualMarkedWordSum x) =
      (Real.sqrt (((∑ j, l j) + k : ℕ) : ℝ) / Real.sqrt (k : ℝ)) •
          actualMarkedBridgeScaledEndpoint ((∑ j, l j) + k) z -
        actualMarkedBridgeBlockLinearReadout
          (fun j => Real.sqrt (l j : ℝ) / Real.sqrt (k : ℝ))
          (actualMarkedWordMultiblockEndpoints l x) := by
  let m := ∑ j, l j
  let w (j : Fin r) := actualMarkedWordSum (actualMarkedWordMultiblockPartition l x j)
  have hSum : actualMarkedWordSum x = ∑ j, w j := actualMarkedWordSum_multiblock l x
  have hmk : 0 < m + k := hk.trans_le (Nat.le_add_left _ _)
  have hFirst (j : Fin r) : Real.sqrt (l j : ℝ) * (actualMarkedBridgeScaledEndpoint (l j) (w j)).1 =
      (w j).1 := unscale_first (hl j) (w j)
  have hSecond (j : Fin r) : Real.sqrt (l j : ℝ) *
      (actualMarkedBridgeScaledEndpoint (l j) (w j)).2 =
        (w j).2 - (l j : ℝ) * actualBCMarkedRedMean := unscale_second (hl j) (w j)
  have hRead :
      actualMarkedBridgeBlockLinearReadout
        (fun j => Real.sqrt (l j : ℝ) / Real.sqrt (k : ℝ))
        (actualMarkedWordMultiblockEndpoints l x) =
      (Real.sqrt (k : ℝ))⁻¹ •
        ∑ j, (((w j).1 : ℝ), ((w j).2 : ℝ) - (l j : ℝ) * actualBCMarkedRedMean) := by
    rw [actualMarkedBridgeBlockLinearReadout, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hPair : Real.sqrt (l j : ℝ) • actualMarkedBridgeScaledEndpoint (l j) (w j) =
        (((w j).1 : ℝ), ((w j).2 : ℝ) - (l j : ℝ) * actualBCMarkedRedMean) :=
      Prod.ext (hFirst j) (hSecond j)
    have h := congrArg (fun p : ℝ × ℝ => (Real.sqrt (k : ℝ))⁻¹ • p) hPair
    change (Real.sqrt (l j : ℝ) / Real.sqrt (k : ℝ)) •
      actualMarkedBridgeScaledEndpoint (l j) (w j) = _
    simpa only [div_eq_mul_inv, smul_smul,
      mul_comm (Real.sqrt (k : ℝ))⁻¹] using h
  have hFull :
      Real.sqrt ((m + k : ℕ) : ℝ) • actualMarkedBridgeScaledEndpoint (m + k) z =
        ((z.1 : ℝ), (z.2 : ℝ) - ((m + k : ℕ) : ℝ) * actualBCMarkedRedMean) :=
    Prod.ext (unscale_first hmk z) (unscale_second hmk z)
  rw [hRead, div_eq_inv_mul, ← smul_smul, hFull, ← smul_sub]
  unfold actualMarkedBridgeScaledEndpoint
  congr 1
  rw [hSum]
  apply Prod.ext
  · simp [Int.cast_sub, Prod.fst_sum, Int.cast_sum]
  · simp only [Prod.snd_sub, Prod.snd_sum, Int.cast_sub, Int.cast_sum,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum, Nat.cast_add]
    unfold m
    ring

end WP.V5.Brownian.BC.OrdinaryOffspring
