import Papers.WP.Proof.Probability.GaussianRadialWiener
import Papers.WP.Proof.Probability.OriginalWienerPastFuture

/-! The radial transition acts on the same Wiener sample with its entire
past. The endpoint uses the ordinary killed half-line kernel. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Set WithLp MeasureTheory ProbabilityTheory WP.V5.Brownian.TangentCoding
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

private abbrev R3 := EuclideanSpace ℝ (Fin 3)
private abbrev PastTuple (s : ℝ≥0) := Fin 3 → C(Iic s, ℝ)

private def originalWienerPast (s : ℝ≥0) (B : RadialWienerCoordinates) : PastTuple s :=
  fun i => wienerPast s (B i)

private def originalWienerFuture (s : ℝ≥0) (B : RadialWienerCoordinates) : RadialWienerCoordinates :=
  fun i => wienerFuture s (B i)

/-- The actual anchored vector read from the compact path past at its terminal time. -/
def radialWienerPastEndpoint (v : R3) (s : ℝ≥0) (X : PastTuple s) : R3 :=
  v + toLp 2 (fun i => X i ⟨s,mem_Iic.mpr le_rfl⟩ - X i ⟨0,mem_Iic.mpr zero_le⟩)

private theorem measurable_radialWienerPastEndpoint (v : R3) (s : ℝ≥0) :
    Measurable (radialWienerPastEndpoint v s) := by
  unfold radialWienerPastEndpoint
  apply measurable_const.add
  apply (PiLp.continuous_toLp _ _).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  exact ((ContinuousMap.measurable_eval (⟨s,mem_Iic.mpr le_rfl⟩ : Iic s)).comp (measurable_pi_apply i)).sub
    ((ContinuousMap.measurable_eval (⟨0,mem_Iic.mpr zero_le⟩ : Iic s)).comp (measurable_pi_apply i))

private theorem originalWienerVector_add_time (s t : ℝ≥0) (B : RadialWienerCoordinates) :
    originalWienerVector (s+t) B = originalWienerVector s B +
      originalWienerVector t (originalWienerFuture s B) := by
  ext i
  change B i (s+t) - B i 0 = (B i s - B i 0) +
    ((B i (s+t) - B i s) - (B i (s+0) - B i s))
  rw [add_zero]
  ring

private theorem ae_shiftedOriginalWienerVector_ne_zero (v : R3) (s : ℝ≥0)
    (h : v ≠ 0 ∨ 0 < s) :
    ∀ᵐ B ∂radialWienerCoordinatesLaw, v+originalWienerVector s B ≠ 0 := by
  by_cases hs : 0 < s
  · let f (B : RadialWienerCoordinates) := ‖v+originalWienerVector s B‖
    have hf : Measurable f := (measurable_const.add (measurable_originalWienerVector s)).norm
    have hAC : radialWienerCoordinatesLaw.map f ≪ volume.restrict (Ioi (0:ℝ)) := by
      by_cases hv : v = 0
      · subst v
        have hSame : f = fun B => radialWiener B s := by
          funext B
          change ‖(0:R3)+originalWienerVector s B‖ = ‖originalWienerVector s B‖
          rw [zero_add]
        rw [hSame, original_radialWiener_entrance s hs]
        exact withDensity_absolutelyContinuous _ _
      · change radialWienerCoordinatesLaw.map (fun B => ‖v+originalWienerVector s B‖) ≪ _
        rw [originalWienerVector_radial_transition s hs v hv,
          killedWienerEndpoint_eq_withDensity s hs ‖v‖ (norm_nonneg _),
          ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
        exact (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous _ _)
    have hPos : ∀ᵐ y ∂radialWienerCoordinatesLaw.map f, y ∈ Ioi (0:ℝ) :=
      hAC.ae_le (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [ae_of_ae_map hf.aemeasurable hPos] with B hB
    exact norm_pos_iff.mp hB
  · have hs0 : s = 0 := le_antisymm (le_of_not_gt hs) zero_le
    have hv : v ≠ 0 := h.resolve_right hs
    apply ae_of_all
    intro B
    have h0 : originalWienerVector 0 B = 0 := by
      unfold originalWienerVector
      simp only [sub_self]
      change toLp 2 (0 : Fin 3 → ℝ) = 0
      exact toLp_zero 2
    rwa [hs0, h0, add_zero]

/-- The exact Markov integration identity at a real cut time on the
original three-coordinate source. Tests may use the entire compact past. -/
theorem shifted_radialWiener_markov_lintegral (v : R3) (s t : ℝ≥0)
    (h : v ≠ 0 ∨ 0 < s) (ht : 0 < t)
    (φ : PastTuple s × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ B, φ ((fun i => wienerPast s (B i)), ‖v+originalWienerVector (s+t) B‖)
      ∂radialWienerCoordinatesLaw) =
      ∫⁻ X, ∫⁻ y, φ (X,y) ∂(killedWienerEndpoint t ‖radialWienerPastEndpoint v s X‖).withDensity
        (fun y => ENNReal.ofReal (y/‖radialWienerPastEndpoint v s X‖))
          ∂radialWienerCoordinatesLaw.map (fun B i => wienerPast s (B i)) := by
  let P := radialWienerCoordinatesLaw
  let A := originalWienerPast s
  let Q := originalWienerFuture s
  let V := radialWienerPastEndpoint v s
  let U (p : PastTuple s × RadialWienerCoordinates) :=
    φ (p.1, ‖V p.1 + originalWienerVector t p.2‖)
  have hA : Measurable A := measurable_pi_iff.mpr fun i =>
    (measurable_wienerPast s).comp (measurable_pi_apply i)
  have hQ : Measurable Q := measurable_pi_iff.mpr fun i =>
    (measurable_wienerFuture s).comp (measurable_pi_apply i)
  have hV := measurable_radialWienerPastEndpoint v s
  have hU : Measurable U := hφ.comp (measurable_fst.prodMk
    (((hV.comp measurable_fst).add ((measurable_originalWienerVector t).comp measurable_snd)).norm))
  have hvA : ∀ᵐ X ∂P.map A, V X ≠ 0 := by
    have hm : MeasurableSet {X | V X ≠ 0} :=
      (measurableSet_eq_fun hV measurable_const).compl
    apply (ae_map_iff hA.aemeasurable hm).2
    exact ae_shiftedOriginalWienerVector_ne_zero v s h
  calc
    _ = ∫⁻ B, U (A B,Q B) ∂P := by
      apply lintegral_congr
      intro B
      change φ (A B, ‖v+originalWienerVector (s+t) B‖) =
        φ (A B, ‖(v+originalWienerVector s B)+originalWienerVector t (Q B)‖)
      rw [originalWienerVector_add_time, add_assoc]
    _ = ∫⁻ p, U p ∂P.map (fun B => (A B,Q B)) :=
      (lintegral_map hU (hA.prodMk hQ)).symm
    _ = ∫⁻ X, ∫⁻ B, φ (X, ‖V X + originalWienerVector t B‖) ∂P ∂P.map A := by
      have hLaw : P.map (fun B => (A B,Q B)) = (P.map A).prod P :=
        original_radialWiener_past_future s
      rw [hLaw, lintegral_prod _ hU.aemeasurable]
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hvA] with X hX
      have hSlice : Measurable (fun y => φ (X,y)) := hφ.comp (measurable_const.prodMk measurable_id)
      have hEnd : Measurable (fun B => ‖V X+originalWienerVector t B‖) :=
        (measurable_const.add (measurable_originalWienerVector t)).norm
      rw [← lintegral_map hSlice hEnd, originalWienerVector_radial_transition t ht (V X) hX]

end WP.Probability.Wiener
