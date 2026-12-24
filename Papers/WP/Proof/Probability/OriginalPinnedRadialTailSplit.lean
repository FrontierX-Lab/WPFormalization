import Papers.WP.Proof.Probability.OriginalWienerVectorBridge

/-! The physical right window of the original pinned radial path. -/

noncomputable section

open Set WithLp
open scoped NNReal

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

/-- The global centered coordinate at reverse right-window time is the
local centered future coordinate plus the linear interpolation of the
original pinned value at the right-window cut. -/
theorem wienerCompactBridge_reverse_tail_split (c b r : ℝ≥0)
    (hb : 0 < b) (hr : r ≤ b) (w : C(ℝ≥0, ℝ)) :
    wienerCompactBridge (c + b) w
        ⟨c + (b - r), mem_Iic.mpr (add_le_add (le_refl c) (show b - r ≤ b from tsub_le_self))⟩ =
      wienerCompactBridge b (wienerFuture c w) ⟨b - r, mem_Iic.mpr tsub_le_self⟩ +
        (r : ℝ) / (b : ℝ) *
          wienerCompactBridge (c + b) w ⟨c, mem_Iic.mpr le_self_add⟩ := by
  change w (c + (b - r)) - (↑(c + (b - r)) / ↑(c + b) : ℝ) * w (c + b) =
    (w (c + (b - r)) - w c) - (↑(b - r) / ↑b : ℝ) * (w (c + b) - w c) +
      (↑r / ↑b : ℝ) * (w c - (↑c / ↑(c + b) : ℝ) * w (c + b))
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hc' : 0 ≤ (c : ℝ) := c.coe_nonneg
  have hT : 0 < (c : ℝ) + b := add_pos_of_nonneg_of_pos hc' hb'
  simp only [NNReal.coe_add, NNReal.coe_sub hr]
  field_simp [hb'.ne', hT.ne']
  ring

/-- On the original three coordinates, the physical time-reversed radial
right window is reconstructed from the pinned cut vector and the local
future bridge residual at the same physical time. -/
theorem wienerCompactPinnedRadius_reverse_tail_split (c b r : ℝ≥0)
    (hb : 0 < b) (hr : r ≤ b) (B : RadialWienerCoordinates) :
    wienerCompactPinnedRadius (c + b) B
        ⟨c + (b - r), mem_Iic.mpr (add_le_add (le_refl c) (show b - r ≤ b from tsub_le_self))⟩ =
      ‖(toLp 2 (fun i : Fin 3 =>
        wienerVectorBridge b (fun j => wienerFuture c (B j)) i ⟨b - r, mem_Iic.mpr tsub_le_self⟩ +
          (r : ℝ) / (b : ℝ) *
            wienerVectorBridge (c + b) B i ⟨c, mem_Iic.mpr le_self_add⟩) :
        EuclideanSpace ℝ (Fin 3))‖ := by
  rw [wienerCompactPinnedRadius_apply]
  apply congrArg (norm : EuclideanSpace ℝ (Fin 3) → ℝ)
  apply congrArg (toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3))
  funext i
  exact wienerCompactBridge_reverse_tail_split c b r hb hr (B i)

end WP.Probability.Wiener
