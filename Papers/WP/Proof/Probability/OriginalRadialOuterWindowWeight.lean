import Papers.WP.Proof.Probability.OriginalWienerRadialWindowGapHeat
import Papers.WP.Proof.Probability.OriginalRadialPinningDensity

/-! The actual forward radial history and the independent original
right radial window, combined through the quadratic entrance density. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory ProbabilityTheory WithLp
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

private abbrev R3 := EuclideanSpace ℝ (Fin 3)
private abbrev Ω := RadialWienerCoordinates
private abbrev P := radialWienerCoordinatesLaw

/-- Joint measurability when a test of the original right window depends
on a Borel parameter as well as on the terminal height. -/
theorem measurable_wienerRadialWindowGivenHeight_pair_lintegral {A : Type*} [MeasurableSpace A]
    (b : ℝ≥0) (φ : A × C(Iic b,ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
    Measurable (fun p : A × ℝ => ∫⁻ g, φ (p.1,g) ∂wienerRadialWindowGivenHeight b p.2) := by
  let ν := P.map (wienerVectorBridge b)
  let F (p : (A × ℝ) × VectorBridgeCoordinates b) :=
    (p.1.1,reconstructWienerRadius b (ofLp (radialWienerStartOnAxis p.1.2),p.2))
  have hV : Measurable (fun y => ofLp (radialWienerStartOnAxis y)) :=
    (PiLp.continuous_ofLp _ _).measurable.comp continuous_radialWienerStartOnAxis.measurable
  have hF : Measurable F := measurable_fst.fst.prodMk
    ((measurable_reconstructWienerRadius b).comp ((hV.comp measurable_fst.snd).prodMk measurable_snd))
  have hQ (p : A × ℝ) : (∫⁻ g, φ (p.1,g) ∂wienerRadialWindowGivenHeight b p.2) =
      ∫⁻ G, φ (F (p,G)) ∂ν :=
    lintegral_map (hφ.comp measurable_prodMk_left)
      ((measurable_reconstructWienerRadius b).comp measurable_prodMk_left)
  rw [show (fun p : A × ℝ => ∫⁻ g, φ (p.1,g) ∂wienerRadialWindowGivenHeight b p.2) =
    (fun p : A × ℝ => ∫⁻ G, φ (F (p,G)) ∂ν) from funext hQ]
  exact (hφ.comp hF).lintegral_prod_right'

/-- The actual compact radial left window and the later endpoint are
related by the quadratic density of the actual radial transition. -/
theorem original_radialWiener_window_gapEndpoint_lintegral
    (a s : ℝ≥0) (ha : 0 < a) (hs : 0 < s)
    (φ : C(Iic a,ℝ) × ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ B, φ (wienerPast a (radialWiener B),radialWiener B (a+s)) ∂P) =
      ∫⁻ B, (∫⁻ y in Ioi (0:ℝ),
        ENNReal.ofReal (y^2 * radialEndpointCoefficient s (radialWiener B a) y) *
          φ (wienerPast a (radialWiener B),y) ∂(volume : Measure ℝ)) ∂P := by
  let A (B : Ω) := fun i => wienerPast a (B i)
  let U (B : Ω) := fun i => wienerFuture a (B i)
  let V := radialWienerPastEndpoint (0:R3) a
  let L := historyRadialReadout a
  let η := volume.restrict (Ioi (0:ℝ))
  let ψ (p : RadialWienerHistory a × Ω) :=
    φ (L p.1,‖V p.1+originalWienerVector s p.2‖)
  have hA : Measurable A := measurable_pi_iff.mpr fun i =>
    (measurable_wienerPast a).comp (measurable_pi_apply i)
  have hU : Measurable U := measurable_pi_iff.mpr fun i =>
    (measurable_wienerFuture a).comp (measurable_pi_apply i)
  have hV : Measurable V := by
    unfold V radialWienerPastEndpoint
    apply measurable_const.add
    apply (PiLp.continuous_toLp _ _).measurable.comp
    exact measurable_pi_iff.mpr fun i =>
      ((ContinuousMap.measurable_eval (⟨a,mem_Iic.mpr le_rfl⟩ : Iic a)).comp
        (measurable_pi_apply i)).sub ((ContinuousMap.measurable_eval
          (⟨0,mem_Iic.mpr zero_le⟩ : Iic a)).comp (measurable_pi_apply i))
  have hEll : Measurable L := measurable_historyRadialReadout a
  have hψ : Measurable ψ := hφ.comp ((hEll.comp measurable_fst).prodMk
    (((hV.comp measurable_fst).add ((measurable_originalWienerVector s).comp measurable_snd)).norm))
  have hLA (B : Ω) : L (A B) = wienerPast a (radialWiener B) := rfl
  have hVA (B : Ω) : V (A B) = originalWienerVector a B := zero_add _
  have hNorm (B : Ω) : ‖V (A B)+originalWienerVector s (U B)‖ = radialWiener B (a+s) := by
    rw [hVA]
    change ‖originalWienerVector a B+originalWienerVector s (U B)‖ =
      ‖originalWienerVector (a+s) B‖
    congr 1
    ext i
    change (B i a-B i 0)+((B i (a+s)-B i a)-(B i (a+0)-B i a)) = B i (a+s)-B i 0
    rw [add_zero]
    ring
  have hPos : ∀ᵐ X ∂P.map A, V X ≠ 0 := by
    have hAE : ∀ᵐ y ∂P.map (fun B => radialWiener B a), y ∈ Ioi (0:ℝ) := by
      rw [original_radialWiener_entrance a ha]
      exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
    have hBase : ∀ᵐ B ∂P, radialWiener B a ∈ Ioi (0:ℝ) :=
      ae_of_ae_map ((ContinuousMap.measurable_eval a).comp measurable_radialWiener).aemeasurable hAE
    apply (ae_map_iff hA.aemeasurable (measurableSet_eq_fun hV measurable_const).compl).2
    filter_upwards [hBase] with B hB
    rw [hVA]
    exact norm_pos_iff.mp hB
  let F (X : RadialWienerHistory a) := ∫⁻ y, ENNReal.ofReal (y^2 *
    radialEndpointCoefficient s ‖V X‖ y) * φ (L X,y) ∂η
  have hF : Measurable F := by
    have hG : Measurable (fun p : RadialWienerHistory a × ℝ =>
        ENNReal.ofReal (p.2^2 * radialEndpointCoefficient s ‖V p.1‖ p.2) * φ (L p.1,p.2)) := by
      refine (ENNReal.continuous_ofReal.measurable.comp ?_).mul
        (hφ.comp ((hEll.comp measurable_fst).prodMk measurable_snd))
      unfold radialEndpointCoefficient gaussianPDFReal
      fun_prop
    exact hG.lintegral_prod_right'
  calc
    _ = ∫⁻ B, ψ (A B,U B) ∂P := by
      apply lintegral_congr
      intro B
      change φ (wienerPast a (radialWiener B),radialWiener B (a+s)) =
        φ (L (A B),‖V (A B)+originalWienerVector s (U B)‖)
      rw [hNorm,hLA]
    _ = ∫⁻ p, ψ p ∂(P.map A).prod P := by
      rw [← original_radialWiener_past_future a]
      exact (lintegral_map hψ (hA.prodMk hU)).symm
    _ = ∫⁻ X, ∫⁻ B, ψ (X,B) ∂P ∂P.map A := lintegral_prod _ hψ.aemeasurable
    _ = ∫⁻ X, F X ∂P.map A := by
      apply lintegral_congr_ae
      filter_upwards [hPos] with X hX
      have hEnd : Measurable (fun B => ‖V X+originalWienerVector s B‖) :=
        (measurable_const.add (measurable_originalWienerVector s)).norm
      have hTest : Measurable (fun y => φ (L X,y)) :=
        hφ.comp measurable_prodMk_left
      have hWeight : Measurable (fun y => ENNReal.ofReal (y^2*radialEndpointCoefficient s ‖V X‖ y)) := by
        unfold radialEndpointCoefficient gaussianPDFReal
        fun_prop
      change (∫⁻ B, φ (L X,‖V X+originalWienerVector s B‖) ∂P) = F X
      rw [← lintegral_map hTest hEnd,original_shiftedRadial_endpoint_quadraticDensity s hs (V X) hX]
      exact lintegral_withDensity_eq_lintegral_mul _ hWeight hTest
    _ = _ := by
      rw [lintegral_map hF hA]
      apply lintegral_congr
      intro B
      change (∫⁻ y, ENNReal.ofReal (y^2*radialEndpointCoefficient s ‖V (A B)‖ y) *
        φ (L (A B),y) ∂η) = _
      rw [hLA,hVA] <;> rfl

end WP.Probability.Wiener
