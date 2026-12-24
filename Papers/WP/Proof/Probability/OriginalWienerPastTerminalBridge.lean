import Papers.WP.Proof.Probability.OriginalWienerPastFuture
import Papers.WP.Proof.Probability.OriginalWienerVectorBridge

/-! Joint law of the original coordinate prefix, future terminal vector and
future compact bridge on the same three Wiener paths. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

private abbrev Ω := RadialWienerCoordinates
private abbrev P := radialWienerCoordinatesLaw
private abbrev Prefix (c : ℝ≥0) := Fin 3 → C(Iic c, ℝ)

/-- Separate the original full prefix, the Gaussian terminal coordinates of
the cut future and its entire residual bridge. -/
theorem original_radialWiener_past_future_terminal_bridge_joint_law
    (c b : ℝ≥0) (hb : 0 < b) :
    radialWienerCoordinatesLaw.map (fun B : RadialWienerCoordinates =>
      let future := fun i => wienerFuture c (B i)
      (((fun i => wienerPast c (B i)), wienerTerminalCoordinates b future),
        wienerVectorBridge b future)) =
      ((radialWienerCoordinatesLaw.map (fun B i => wienerPast c (B i))).prod
        (Measure.pi (fun _ : Fin 3 => gaussianReal 0 b))).prod
          (radialWienerCoordinatesLaw.map (wienerVectorBridge b)) := by
  let H (B : Ω) (i : Fin 3) := wienerPast c (B i)
  let F (B : Ω) (i : Fin 3) := wienerFuture c (B i)
  let G (U : Ω) := (wienerTerminalCoordinates b U, wienerVectorBridge b U)
  let readout (B : Ω) := ((H B, (G (F B)).1), (G (F B)).2)
  let associate :
      ((Prefix c × WienerTerminalCoordinates) × VectorBridgeCoordinates b) ≃ᵐ
        Prefix c × (WienerTerminalCoordinates × VectorBridgeCoordinates b) :=
    MeasurableEquiv.prodAssoc
  let μ := P.map H
  let ν := Measure.pi (fun _ : Fin 3 => gaussianReal 0 b)
  let ξ := P.map (wienerVectorBridge b)
  have hH : Measurable H := measurable_pi_iff.mpr fun i =>
    (measurable_wienerPast c).comp (measurable_pi_apply i)
  have hF : Measurable F := measurable_pi_iff.mpr fun i =>
    (measurable_wienerFuture c).comp (measurable_pi_apply i)
  have hG : Measurable G :=
    (measurable_wienerTerminalCoordinates b).prodMk (measurable_wienerVectorBridge b)
  have hReadout : Measurable readout :=
    (hH.prodMk (hG.fst.comp hF)).prodMk (hG.snd.comp hF)
  have hPastFuture : P.map (fun B => (H B, F B)) = μ.prod P :=
    original_radialWiener_past_future c
  have hTerminalBridge : P.map G = ν.prod ξ := original_wienerVectorBridge_joint_law b hb
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let _ : IsProbabilityMeasure ξ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_wienerVectorBridge b).aemeasurable).2
      inferInstance
  change P.map readout = (μ.prod ν).prod ξ
  apply associate.measurableEmbedding.map_injective
  calc
    _ = P.map (Prod.map id G ∘ fun B => (H B, F B)) := by
      rw [Measure.map_map associate.measurable hReadout] <;> rfl
    _ = μ.prod (ν.prod ξ) := by
      rw [← Measure.map_map (measurable_id.prodMap hG) (hH.prodMk hF), hPastFuture,
        ← Measure.map_prod_map μ P measurable_id hG, Measure.map_id, hTerminalBridge]
    _ = _ := (measurePreserving_prodAssoc μ ν ξ).map_eq.symm

end WP.Probability.Wiener
