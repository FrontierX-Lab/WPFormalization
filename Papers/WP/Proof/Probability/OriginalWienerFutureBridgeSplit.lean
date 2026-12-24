import Papers.WP.Proof.Probability.OriginalWienerPastTerminalBridge

/-! Split the original Wiener future into its terminal coordinate and its
independent compact residual, retaining the entire actual past. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

private abbrev P := radialWienerCoordinatesLaw
private abbrev Ω := RadialWienerCoordinates

/-- The original compact coordinate history before the cut. -/
def futureBridgeHistory (c : ℝ≥0) (B : Ω) : Fin 3 → C(Iic c,ℝ) :=
  fun i => wienerPast c (B i)

theorem measurable_futureBridgeHistory (c : ℝ≥0) : Measurable (futureBridgeHistory c) :=
  measurable_pi_iff.mpr fun i => (measurable_wienerPast c).comp (measurable_pi_apply i)

/-- The entire original increment path beyond the cut. -/
def futureBridgeIncrements (c : ℝ≥0) (B : Ω) : Ω :=
  fun i => wienerFuture c (B i)

theorem measurable_futureBridgeIncrements (c : ℝ≥0) : Measurable (futureBridgeIncrements c) :=
  measurable_pi_iff.mpr fun i => (measurable_wienerFuture c).comp (measurable_pi_apply i)

/-- Replacing the compact future residual by its original independent
law leaves every Borel test of history and actual terminal values unchanged. -/
theorem original_wienerFutureBridge_split_lintegral (c b : ℝ≥0) (hb : 0 < b)
    (φ : (Fin 3 → C(Iic c,ℝ)) × (WienerTerminalCoordinates × VectorBridgeCoordinates b) → ℝ≥0∞)
    (hφ : Measurable φ) :
    let D (B : Ω) := wienerTerminalCoordinates b (futureBridgeIncrements c B)
    let G (B : Ω) := wienerVectorBridge b (futureBridgeIncrements c B)
    (∫⁻ B, φ (futureBridgeHistory c B,D B,G B) ∂P) =
      ∫⁻ B, ∫⁻ g, φ (futureBridgeHistory c B,D B,g) ∂P.map (wienerVectorBridge b) ∂P := by
  intro D G
  let A := futureBridgeHistory c
  let U := futureBridgeIncrements c
  let L := P.map A
  let K := P.map (wienerVectorBridge b)
  let Γ := Measure.pi (fun _ : Fin 3 => gaussianReal 0 b)
  let J (B : Ω) := ((A B,D B),G B)
  let Ψ (p : ((Fin 3 → C(Iic c,ℝ)) × WienerTerminalCoordinates) ×
      VectorBridgeCoordinates b) := φ (p.1.1,p.1.2,p.2)
  have hA : Measurable A := measurable_futureBridgeHistory c
  have hU : Measurable U := measurable_futureBridgeIncrements c
  have hD : Measurable D := (measurable_wienerTerminalCoordinates b).comp hU
  have hG : Measurable G := (measurable_wienerVectorBridge b).comp hU
  have hJ : Measurable J := (hA.prodMk hD).prodMk hG
  have hΨ : Measurable Ψ :=
    hφ.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  let _ : IsProbabilityMeasure K := (Measure.isProbabilityMeasure_map_iff
    (measurable_wienerVectorBridge b).aemeasurable).2 inferInstance
  have hLaw : P.map J = (L.prod Γ).prod K :=
    original_radialWiener_past_future_terminal_bridge_joint_law c b hb
  have hMap : P.map (fun B => (A B,D B)) = L.prod Γ := by
    have h := congrArg (Measure.map (Prod.fst :
      ((Fin 3 → C(Iic c,ℝ)) × WienerTerminalCoordinates) × VectorBridgeCoordinates b →
        (Fin 3 → C(Iic c,ℝ)) × WienerTerminalCoordinates)) hLaw
    rw [Measure.map_map measurable_fst hJ,Measure.map_fst_prod,measure_univ,one_smul] at h
    exact h
  calc
    _ = ∫⁻ p, Ψ p ∂P.map J := (lintegral_map hΨ hJ).symm
    _ = ∫⁻ p, Ψ p ∂(L.prod Γ).prod K := by rw [hLaw]
    _ = ∫⁻ p, ∫⁻ g, Ψ (p,g) ∂K ∂L.prod Γ := lintegral_prod _ hΨ.aemeasurable
    _ = _ := by
      rw [← hMap,lintegral_map hΨ.lintegral_prod_right' (hA.prodMk hD)]

end WP.Probability.Wiener
