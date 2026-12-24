import Papers.WP.Proof.Probability.OriginalWienerTerminalPinning
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.WienerAncestorLowWindows

/-! Identify the pinned compact radius with the literal finite CLG
excursion at duration Λ⁴ and amplitude Λ². -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Set MeasureTheory ProbabilityTheory WithLp Filter
open scoped NNReal ENNReal Topology

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

private abbrev P := radialWienerCoordinatesLaw

/-- Read the paper's real lifetime on its compact nonnegative-time domain. -/
def compactRadialLifetime (T : ℝ≥0) (e : C(ℝ,ℝ)) : C(Iic T,ℝ) :=
  e.comp ⟨fun t : Iic T => (t.val:ℝ), by fun_prop⟩

theorem measurable_compactRadialLifetime (T : ℝ≥0) :
    Measurable (compactRadialLifetime T) := by
  let _ : CompactSpace (Iic T) := compact_wienerTime T
  exact ContinuousMap.measurable_iff_eval.mpr fun t =>
    ContinuousMap.measurable_eval (t.val:ℝ)

private def rescaleCoordinates (a : ℝ≥0) (B : RadialWienerCoordinates) :
    RadialWienerCoordinates := fun i => wienerRescale a (B i)

private theorem measurable_rescaleCoordinates (a : ℝ≥0) :
    Measurable (rescaleCoordinates a) :=
  measurable_pi_iff.mpr fun i => (measurable_wienerRescale a).comp (measurable_pi_apply i)

private theorem rescaleCoordinates_law (a : ℝ≥0) (ha : 0 < a) :
    P.map (rescaleCoordinates a) = P := by
  change ((Measure.pi (fun _ : Fin 3 => standardWienerPathLaw.toMeasure)).map
    (fun B i => wienerRescale a (B i))) =
      Measure.pi (fun _ : Fin 3 => standardWienerPathLaw.toMeasure)
  rw [Measure.pi_map_pi (f := fun _ : Fin 3 => wienerRescale a)
    (fun _ => (measurable_wienerRescale a).aemeasurable)]
  simp only [standardWienerPathLaw_map_rescale a ha]

private theorem pinnedRadius_rescale (Λ : ℝ) (hΛ : 0 < Λ) (B : RadialWienerCoordinates) :
    let T := (Λ^4).toNNReal
    let a := (Λ^2).toNNReal
    wienerCompactPinnedRadius T B =
      compactRadialLifetime T (scaledRadialLifetime Λ (excursionRadialBridge (rescaleCoordinates a B))) := by
  intro T a
  have hA : (a:ℝ) = Λ^2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hT : (T:ℝ) = Λ^4 := Real.coe_toNNReal _ (by positivity)
  have ha : 0 < (a:ℝ) := hA.symm ▸ pow_pos hΛ 2
  have hTpos : 0 < (T:ℝ) := hT.symm ▸ pow_pos hΛ 4
  have hA2 : a^2 = T := by
    apply NNReal.eq
    rw [NNReal.coe_pow,hA,hT]
    ring
  apply ContinuousMap.ext
  intro t
  let u : ℝ := (t.val:ℝ)/Λ^4
  have ht : (t.val:ℝ) ≤ (T:ℝ) := by exact_mod_cast t.property
  have hu : u ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg t.val.prop (pow_pos hΛ 4).le, (div_le_one (pow_pos hΛ 4)).mpr ?_⟩
    exact ht.trans_eq hT
  have hTime : a^2*u.toNNReal = t.val := by
    apply NNReal.eq
    rw [NNReal.coe_mul, hA2, Real.coe_toNNReal _ hu.1, hT]
    dsimp [u]
    field_simp [ne_of_gt (pow_pos hΛ 4)]
  have hEnd : a^2*(1:ℝ≥0) = T := by rw [mul_one,hA2]
  rw [wienerCompactPinnedRadius_apply]
  change _ = Λ^2 * excursionRadialBridge (rescaleCoordinates a B) u
  rw [excursionRadialBridge_apply_of_mem _ hu]
  have hRaw (s : ℝ≥0) (i : Fin 3) : rescaleCoordinates a B i s =
      (a:ℝ)⁻¹ * B i (a^2*s) := rfl
  simp only [hRaw,hTime,hEnd,hT]
  let V : EuclideanSpace ℝ (Fin 3) :=
    toLp 2 (fun i => B i t.val-u*B i T)
  have hV : (toLp 2 (fun i : Fin 3 =>
      (a:ℝ)⁻¹*B i t.val-u*((a:ℝ)⁻¹*B i T)) : EuclideanSpace ℝ (Fin 3)) =
      (a:ℝ)⁻¹ • V := by
    ext i
    change (a:ℝ)⁻¹*B i t.val-u*((a:ℝ)⁻¹*B i T) =
      (a:ℝ)⁻¹*(B i t.val-u*B i T)
    ring
  change ‖V‖ = Λ^2 * ‖(toLp 2 (fun i : Fin 3 =>
    (a:ℝ)⁻¹*B i t.val-u*((a:ℝ)⁻¹*B i T)) : EuclideanSpace ℝ (Fin 3))‖
  rw [hV,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),
    ← hA,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]

/-- The actual finite CLG radial excursion is the identified compact
pinned Wiener radius at its precise duration and height scales. -/
theorem original_pinnedRadius_scaledExcursion_law (Λ : ℝ) (hΛ : 0 < Λ) :
    let T := (Λ^4).toNNReal
    P.map (wienerCompactPinnedRadius T) =
      (scaledExcursionRadialBridgeLaw Λ).toMeasure.map (compactRadialLifetime T) := by
  intro T
  let a := (Λ^2).toNNReal
  let E := scaledRadialLifetime Λ ∘ excursionRadialBridge
  let F := compactRadialLifetime T ∘ E
  have ha : 0 < a := Real.toNNReal_pos.mpr (pow_pos hΛ 2)
  have hE : Measurable E := (measurable_scaledRadialLifetime Λ).comp measurable_excursionRadialBridge
  have hF : Measurable F := (measurable_compactRadialLifetime T).comp hE
  have hS : (scaledExcursionRadialBridgeLaw Λ).toMeasure = P.map E := by
    change (P.map excursionRadialBridge).map (scaledRadialLifetime Λ) = _
    exact Measure.map_map (measurable_scaledRadialLifetime Λ) measurable_excursionRadialBridge
  have hPinned : wienerCompactPinnedRadius T = F ∘ rescaleCoordinates a := by
    funext B
    exact pinnedRadius_rescale Λ hΛ B
  rw [hPinned, ← Measure.map_map hF (measurable_rescaleCoordinates a), rescaleCoordinates_law a ha,
    hS, Measure.map_map (measurable_compactRadialLifetime T) hE]

end WP.Probability.Wiener
