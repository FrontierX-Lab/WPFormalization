import Papers.WP.Proof.Geometry.MeasuredScaling.CompactTransfer
import Papers.WP.Proof.RandomGeometry.V5BCNative.IntermediateWPScaling
import Papers.WP.Proof.RandomGeometry.V5BCNative.IntermediateBrownianScaling

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.V5.MeasuredGeometry
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology

namespace WP.V5.Brownian

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Brownian.AnalyticClosure

private theorem intermediateSize_pos (R α L : ℝ) (hR : 0 < R) (hα : 0 < α) (hL : 0 < L) :
    0 < intermediateSize R α L := Nat.ceil_pos.mpr (by positivity)

/-- The actual sphere with `intermediateSize + 1` cusps has the same
finite mass multiplier and distance ratio as the comparison Brownian
sphere. Gauss–Bonnet gives the full area carried by the trimming pushforward. -/
theorem actual_intermediate_wp_ghp_rescaling
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [Fintype (ParabolicCuspClass Γ)] (o : OrbitSurface Γ)
    (hArea : OrbitSurface.area Γ univ ≠ ⊤) (R α L : ℝ)
    (hR : 0 < R) (hα : 0 < α) (hL : 0 < L)
    (hSphere : geometricGenus Γ hArea = 0)
    (hCusps : Fintype.card (ParabolicCuspClass Γ) = intermediateSize R α L + 1) :
    let m := intermediateSize R α L
    let d := (m : ℝ) ^ (1 / 4 : ℝ)
    let hd : 0 < d := Real.rpow_pos_of_pos (by exact_mod_cast intermediateSize_pos R α L hR hα hL) _
    let b := (2 * Real.pi * ((m : ℝ) - 1) / (vWP * L ^ 4)).toNNReal
    toCompactGHP (scaledIntermediateTrimPointedMeasured Γ o hArea L hL) =
      compactGHPRescale (d / L) (div_pos hd hL) b
        (toCompactGHP (originalSphereScaledTrimPointedMeasured Γ o hArea d⁻¹ (inv_pos.mpr hd))) := by
  intro m d hd b
  have hCount : cuspNumber Γ = m + 1 := by
    simpa only [cuspNumber, Nat.card_eq_fintype_card] using hCusps
  have hNat : negativeEuler Γ hArea + 2 = m + 1 := by
    simpa only [hSphere, mul_zero, zero_add, hCount] using negativeEuler_eq Γ hArea
  have hEuler : (negativeEuler Γ hArea : ℝ) = (m : ℝ) - 1 := by
    have h := congrArg ((↑) : ℕ → ℝ) hNat
    push_cast at h
    linarith
  have hMass : ((vWP * L ^ 4)⁻¹).toNNReal * (OrbitSurface.area Γ univ).toNNReal = b := by
    apply Subtype.ext
    have hDen : 0 < vWP * L ^ 4 := mul_pos actual_vWP_pos (pow_pos hL 4)
    have hNum : 0 ≤ 2 * Real.pi * ((m : ℝ) - 1) := by
      rw [← hEuler]
      positivity
    change ((↑((vWP * L ^ 4)⁻¹).toNNReal) : ℝ) * (OrbitSurface.area Γ univ).toReal = (b : ℝ)
    rw [geometric_gauss_bonnet Γ hArea, hEuler, ENNReal.toReal_ofReal hNum,
      Real.coe_toNNReal _ (inv_nonneg.mpr hDen.le)]
    dsimp [b]
    rw [max_eq_left (div_nonneg hNum hDen.le)]
    ring
  let X := originalSphereScaledTrimPointedMeasured Γ o hArea d⁻¹ (inv_pos.mpr hd)
  have hRatio : L⁻¹ / d⁻¹ = d / L := by field_simp
  have hPos : (⟨L⁻¹ / d⁻¹, div_pos (inv_pos.mpr hL) (inv_pos.mpr hd)⟩ : Ioi (0 : ℝ)) =
      ⟨d / L, div_pos hd hL⟩ := Subtype.ext hRatio
  have hRescale := congrArg (fun t : Ioi (0 : ℝ) => scaleCompact X t.1 t.2 b) hPos
  change scaleCompact X (L⁻¹ / d⁻¹) _ b = scaleCompact X (d / L) _ b at hRescale
  have he := actual_intermediate_wp_trim_rescaled Γ o hArea L d⁻¹ hL (inv_pos.mpr hd)
  change RootedMeasuredIsometry _ (scaleCompact X (L⁻¹ / d⁻¹) _ _).toPointedMeasured at he
  rw [hMass, hRescale] at he
  exact Quot.sound he

end WP.V5.Brownian
