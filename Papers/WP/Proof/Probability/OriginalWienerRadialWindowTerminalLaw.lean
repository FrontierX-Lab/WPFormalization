import Papers.WP.Proof.Probability.OriginalWienerCoordinatePathRotation
import Papers.WP.Proof.Probability.OriginalRadialGapMarkov

/-! The original compact radial window under any measurable weight on
its literal terminal vector. The residual keeps its entire original
path law, and the radial readout depends on the terminal norm. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory ProbabilityTheory WithLp
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

private abbrev R3 := EuclideanSpace ℝ (Fin 3)
private abbrev Ω := RadialWienerCoordinates
private abbrev Coord := WienerTerminalCoordinates
private abbrev P := radialWienerCoordinatesLaw

/-- The law of the whole compact radial window reconstructed from
the original residual at a prescribed terminal height. -/
def wienerRadialWindowGivenHeight (T : ℝ≥0) (y : ℝ) : Measure C(Iic T,ℝ) :=
  wienerRadialWindowGivenVector T (radialWienerStartOnAxis y)

theorem wienerRadialWindowGivenVector_eq_givenHeight (T : ℝ≥0) (v : R3) :
    wienerRadialWindowGivenVector T v = wienerRadialWindowGivenHeight T ‖v‖ := by
  apply wienerRadialWindowGivenVector_eq_of_norm_eq
  rw [norm_radialWienerStartOnAxis,abs_of_nonneg (norm_nonneg v)]

theorem measurable_wienerRadialWindowGivenHeight_lintegral (T : ℝ≥0)
    (φ : C(Iic T,ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
    Measurable (fun y => ∫⁻ p, φ p ∂wienerRadialWindowGivenHeight T y) := by
  let ν := P.map (wienerVectorBridge T)
  let F (p : ℝ × VectorBridgeCoordinates T) :=
    reconstructWienerRadius T (ofLp (radialWienerStartOnAxis p.1),p.2)
  have hV : Measurable (fun y => ofLp (radialWienerStartOnAxis y)) :=
    (PiLp.continuous_ofLp _ _).measurable.comp continuous_radialWienerStartOnAxis.measurable
  have hF : Measurable F := (measurable_reconstructWienerRadius T).comp
    ((hV.comp measurable_fst).prodMk measurable_snd)
  have hQ (y : ℝ) : (∫⁻ p, φ p ∂wienerRadialWindowGivenHeight T y) =
      ∫⁻ G, φ (F (y,G)) ∂ν := by
    let A (G : VectorBridgeCoordinates T) := F (y,G)
    have hA : Measurable A := hF.comp measurable_prodMk_left
    change (∫⁻ p, φ p ∂ν.map A) = ∫⁻ G, φ (A G) ∂ν
    exact lintegral_map hφ hA
  rw [show (fun y : ℝ => ∫⁻ p, φ p ∂wienerRadialWindowGivenHeight T y) =
    (fun y : ℝ => ∫⁻ G, φ (F (y,G)) ∂ν) from funext hQ]
  exact (hφ.comp hF).lintegral_prod_right'

/-- The unanchored terminal coordinate readout equals the anchored
original increment almost surely. -/
theorem ae_wienerTerminalCoordinates_eq_originalVector (T : ℝ≥0) :
    ∀ᵐ B ∂P, wienerTerminalCoordinates T B = ofLp (originalWienerVector T B) := by
  refine ae_radialWiener_eq_norm.mono fun B hB => ?_
  have hZero : (toLp 2 (fun i : Fin 3 => B i 0) : R3) = 0 := by
    apply norm_eq_zero.mp
    simpa only [radialWiener_zero] using (hB 0).symm
  have hCoord (i : Fin 3) : B i 0 = 0 :=
    congrArg (fun v : R3 => ofLp v i) hZero
  change (fun i : Fin 3 => B i T) = fun i : Fin 3 => B i T-B i 0
  simp only [hCoord,sub_zero]

/-- With any nonnegative measurable weight on its actual terminal
vector, the original full radial window is given by the original
terminal Gaussian and its height-conditioned radial window law. -/
theorem original_radialWiener_window_weight_lintegral (T : ℝ≥0) (hT : 0 < T)
    (w : Coord → ℝ≥0∞) (hw : Measurable w)
    (φ : C(Iic T,ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ B, w (ofLp (originalWienerVector T B)) * φ (wienerPast T (radialWiener B)) ∂P) =
      ∫⁻ u, w u * (∫⁻ p, φ p ∂wienerRadialWindowGivenHeight T ‖(toLp 2 u : R3)‖)
        ∂Measure.pi (fun _ : Fin 3 => gaussianReal 0 T) := by
  let ν := P.map (wienerVectorBridge T)
  let Γ := Measure.pi (fun _ : Fin 3 => gaussianReal 0 T)
  let J (B : Ω) := (wienerTerminalCoordinates T B,wienerVectorBridge T B)
  let F (p : Coord × VectorBridgeCoordinates T) := w p.1 * φ (reconstructWienerRadius T p)
  have hJ : Measurable J := (measurable_wienerTerminalCoordinates T).prodMk
    (measurable_wienerVectorBridge T)
  have hF : Measurable F := (hw.comp measurable_fst).mul
    (hφ.comp (measurable_reconstructWienerRadius T))
  have hLaw : P.map J = Γ.prod ν := original_wienerVectorBridge_joint_law T hT
  calc
    _ = ∫⁻ B, F (J B) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [ae_wienerTerminalCoordinates_eq_originalVector T,ae_wienerCompactRadius_eq T]
        with B hEnd hPath
      change w (ofLp (originalWienerVector T B)) * φ (wienerPast T (radialWiener B)) =
        w (wienerTerminalCoordinates T B) * φ (wienerCompactRadius T B)
      rw [hEnd,hPath]
    _ = ∫⁻ p, F p ∂P.map J := (lintegral_map hF hJ).symm
    _ = ∫⁻ p, F p ∂(Γ.prod ν) := by rw [hLaw]
    _ = ∫⁻ u, ∫⁻ G, F (u,G) ∂ν ∂Γ := lintegral_prod F hF.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro u
      let D (G : VectorBridgeCoordinates T) := reconstructWienerRadius T (u,G)
      have hD : Measurable D :=
        (measurable_reconstructWienerRadius T).comp measurable_prodMk_left
      have hEq : ν.map D = wienerRadialWindowGivenHeight T ‖(toLp 2 u : R3)‖ :=
        wienerRadialWindowGivenVector_eq_givenHeight T (toLp 2 u)
      change (∫⁻ G, w u * φ (D G) ∂ν) = _
      have hTest : Measurable (fun G => φ (D G)) := hφ.comp hD
      rw [lintegral_const_mul _ hTest,← lintegral_map hφ hD,hEq]

end WP.Probability.Wiener
