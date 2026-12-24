import Papers.WP.Proof.Probability.OriginalWienerRadialWindowTerminalLaw
import Papers.WP.Proof.Probability.OriginalGaussianCoordinateHeatWeight

/-! The original full right radial window reweighted by the Gaussian
gap heat from a fixed physical left terminal vector. -/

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
private abbrev Coord := WienerTerminalCoordinates
private abbrev P := radialWienerCoordinatesLaw

private def terminalNorm (u : Coord) : ℝ := ‖(toLp 2 u : R3)‖

private theorem measurable_terminalNorm : Measurable terminalNorm :=
  (PiLp.continuous_toLp _ _).measurable.norm

private theorem original_wienerTerminalCoordinates_law (T : ℝ≥0) (hT : 0 < T) :
    P.map (wienerTerminalCoordinates T) = Measure.pi (fun _ : Fin 3 => gaussianReal 0 T) := by
  let ν := P.map (wienerVectorBridge T)
  let J (B : Ω) := (wienerTerminalCoordinates T B,wienerVectorBridge T B)
  have hJ : Measurable J := (measurable_wienerTerminalCoordinates T).prodMk
    (measurable_wienerVectorBridge T)
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (measurable_wienerVectorBridge T).aemeasurable).2 inferInstance
  have hLaw : P.map J = (Measure.pi (fun _ : Fin 3 => gaussianReal 0 T)).prod ν :=
    original_wienerVectorBridge_joint_law T hT
  have h := congrArg (Measure.map (Prod.fst : Coord × VectorBridgeCoordinates T → Coord)) hLaw
  rw [Measure.map_map measurable_fst hJ,Measure.map_fst_prod,measure_univ,one_smul] at h
  exact h

private theorem centeredTerminalNorm_law (T : ℝ≥0) (hT : 0 < T) :
    (Measure.pi (fun _ : Fin 3 => gaussianReal 0 T)).map terminalNorm =
      (volume.restrict (Ioi (0:ℝ))).withDensity
        (fun y => ENNReal.ofReal (y^2) * radialPinningHeat T y) := by
  rw [← original_wienerTerminalCoordinates_law T hT,
    Measure.map_map measurable_terminalNorm (measurable_wienerTerminalCoordinates T)]
  have he : terminalNorm ∘ wienerTerminalCoordinates T =ᵐ[P] fun B => radialWiener B T := by
    filter_upwards [ae_radialWiener_eq_norm] with B hB
    exact (hB T).symm
  rw [Measure.map_congr he,original_radialWiener_entrance T hT]
  apply withDensity_congr_ae
  apply ae_of_all
  intro y
  have hSym : gaussianPDFReal 0 T y = gaussianPDFReal y T 0 := by
    unfold gaussianPDFReal
    rw [show (y-0)^2 = (0-y)^2 by ring]
  have hA : 0 ≤ 2*y^2/(T:ℝ) := by positivity
  change ENNReal.ofReal (2*y^2/(T:ℝ)) * ENNReal.ofReal (gaussianPDFReal 0 T y) =
    ENNReal.ofReal (y^2)*ENNReal.ofReal ((2/(T:ℝ))*gaussianPDFReal y T 0)
  rw [← ENNReal.ofReal_mul hA,← ENNReal.ofReal_mul (sq_nonneg y),hSym]
  congr 1
  ring

/-- Integrate an arbitrary right-window test at its actual terminal
height using the original radial entrance law. -/
theorem original_radialWiener_window_height_lintegral
    (b : ℝ≥0) (hb : 0 < b) (c : ℝ → ℝ≥0∞) (hc : Measurable c)
    (φ : C(Iic b,ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ B, c (radialWiener B b) * φ (wienerPast b (radialWiener B)) ∂P) =
      ∫⁻ y in Ioi (0:ℝ), (ENNReal.ofReal (y^2) * radialPinningHeat b y) *
        (c y * (∫⁻ p, φ p ∂wienerRadialWindowGivenHeight b y)) := by
  let Γ := Measure.pi (fun _ : Fin 3 => gaussianReal 0 b)
  let g (y : ℝ) := ENNReal.ofReal (y^2) * radialPinningHeat b y
  let k (y : ℝ) := ∫⁻ p, φ p ∂wienerRadialWindowGivenHeight b y
  have hF : Measurable terminalNorm := measurable_terminalNorm
  have hk : Measurable k := measurable_wienerRadialWindowGivenHeight_lintegral b φ hφ
  have hg : Measurable g := (by fun_prop : Measurable (fun y : ℝ => ENNReal.ofReal (y^2))).mul
    (measurable_radialPinningHeat b)
  change (∫⁻ B, (c ∘ terminalNorm) (ofLp (originalWienerVector b B)) *
      φ (wienerPast b (radialWiener B)) ∂P) = _
  rw [original_radialWiener_window_weight_lintegral b hb (c ∘ terminalNorm) (hc.comp hF) φ hφ]
  change (∫⁻ u, c (terminalNorm u) * k (terminalNorm u) ∂Γ) = _
  calc
    _ = ∫⁻ y, c y * k y ∂Γ.map terminalNorm := (lintegral_map (hc.mul hk) hF).symm
    _ = ∫⁻ y, c y * k y ∂(volume.restrict (Ioi (0:ℝ))).withDensity g := by
      rw [show Γ.map terminalNorm = (volume.restrict (Ioi (0:ℝ))).withDensity g from
        centeredTerminalNorm_law b hb]
    _ = _ := lintegral_withDensity_eq_lintegral_mul _ hg (hc.mul hk)

private theorem shiftedTerminalNorm_law (T : ℝ≥0) (hT : 0 < T) (v : R3) (hv : v ≠ 0) :
    (Measure.pi (fun i : Fin 3 => gaussianReal (-(ofLp v i)) T)).map terminalNorm =
      (volume.restrict (Ioi (0:ℝ))).withDensity
        (fun y => ENNReal.ofReal (y^2*radialEndpointCoefficient T ‖v‖ y)) := by
  let Γ := Measure.pi (fun _ : Fin 3 => gaussianReal 0 T)
  let S (u : Coord) (i : Fin 3) := -(ofLp v i)+u i
  have hS : Measurable S := measurable_pi_iff.mpr fun i =>
    measurable_const.add (measurable_pi_apply i)
  have hLaw : Γ.map S = Measure.pi (fun i : Fin 3 => gaussianReal (-(ofLp v i)) T) := by
    change (Measure.pi (fun _ : Fin 3 => gaussianReal 0 T)).map
      (fun (u : Coord) i => -(ofLp v i)+u i) = _
    rw [Measure.pi_map_pi (f := fun i r => -(ofLp v i)+r)
      (fun _ => (measurable_const.add measurable_id).aemeasurable)]
    apply congrArg (fun ν : Fin 3 → Measure ℝ => Measure.pi ν)
    funext i
    simpa only [zero_add] using
      gaussianReal_map_const_add (μ := (0:ℝ)) (v := T) (-(ofLp v i))
  have hCom : terminalNorm ∘ S ∘ wienerTerminalCoordinates T =ᵐ[P]
      fun B => ‖-v+originalWienerVector T B‖ := by
    filter_upwards [ae_wienerTerminalCoordinates_eq_originalVector T] with B hB
    change ‖(toLp 2 (S (wienerTerminalCoordinates T B)) : R3)‖ = _
    rw [hB]
    apply congrArg norm
    ext i <;> rfl
  rw [← hLaw,show Γ = P.map (wienerTerminalCoordinates T) from
    (original_wienerTerminalCoordinates_law T hT).symm,
    Measure.map_map hS (measurable_wienerTerminalCoordinates T),
    Measure.map_map measurable_terminalNorm (hS.comp (measurable_wienerTerminalCoordinates T)),
    Measure.map_congr hCom,original_shiftedRadial_endpoint_quadraticDensity T hT (-v)
      (neg_ne_zero.mpr hv),norm_neg]

private theorem measurable_radialEndpointCoefficient_ofReal (T : ℝ≥0) (x : ℝ) :
    Measurable (fun y => ENNReal.ofReal (radialEndpointCoefficient T x y)) := by
  unfold radialEndpointCoefficient gaussianPDFReal
  fun_prop

/-- The original compact right radial window tilted by the actual
Gaussian gap heat from the fixed physical left terminal vector. -/
theorem original_radialWiener_window_gapHeat_lintegral
    (b s : ℝ≥0) (hb : 0 < b) (hs : 0 < s) (v : R3) (hv : v ≠ 0)
    (φ : C(Iic b,ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ B, radialPinningHeat s ‖v+originalWienerVector b B‖ *
      φ (wienerPast b (radialWiener B)) ∂P) =
      ∫⁻ B, ENNReal.ofReal (radialEndpointCoefficient s ‖v‖ (radialWiener B b)) *
        φ (wienerPast b (radialWiener B)) ∂P := by
  let Γ := Measure.pi (fun _ : Fin 3 => gaussianReal 0 b)
  let Γ' := Measure.pi (fun i : Fin 3 => gaussianReal (-(ofLp v i)) s)
  let η := volume.restrict (Ioi (0:ℝ))
  let F := terminalNorm
  let w (u : Coord) := radialPinningHeat s ‖v+(toLp 2 u : R3)‖
  let k (y : ℝ) := ∫⁻ p, φ p ∂wienerRadialWindowGivenHeight b y
  let g (y : ℝ) := radialPinningHeat b y
  let a (y : ℝ) := ENNReal.ofReal (y^2)
  let c (y : ℝ) := ENNReal.ofReal (radialEndpointCoefficient s ‖v‖ y)
  let d (y : ℝ) := ENNReal.ofReal (y^2*radialEndpointCoefficient s ‖v‖ y)
  have hF : Measurable F := measurable_terminalNorm
  have hw : Measurable w := (measurable_radialPinningHeat s).comp
    (measurable_const.add (PiLp.continuous_toLp _ _).measurable).norm
  have hk : Measurable k := measurable_wienerRadialWindowGivenHeight_lintegral b φ hφ
  have hg : Measurable g := measurable_radialPinningHeat b
  have hc : Measurable c := measurable_radialEndpointCoefficient_ofReal s ‖v‖
  have ha : Measurable a := by unfold a; fun_prop
  have hd : Measurable d := by
    unfold d radialEndpointCoefficient gaussianPDFReal
    fun_prop
  have hLeft := original_radialWiener_window_weight_lintegral b hb w hw φ hφ
  have hRight := original_radialWiener_window_weight_lintegral b hb (c ∘ F) (hc.comp hF) φ hφ
  have hHeat : Γ.withDensity w = Γ'.withDensity (g ∘ F) :=
    gaussianCoordinate_heatWeight_comm b s hb hs v
  change (∫⁻ B, w (ofLp (originalWienerVector b B)) * φ (wienerPast b (radialWiener B)) ∂P) =
    ∫⁻ B, (c ∘ F) (ofLp (originalWienerVector b B)) * φ (wienerPast b (radialWiener B)) ∂P
  rw [hLeft,hRight]
  change (∫⁻ u, w u * k (F u) ∂Γ) = ∫⁻ u, c (F u) * k (F u) ∂Γ
  calc
    _ = ∫⁻ u, k (F u) ∂Γ.withDensity w :=
      (lintegral_withDensity_eq_lintegral_mul _ hw (hk.comp hF)).symm
    _ = ∫⁻ u, k (F u) ∂Γ'.withDensity (g ∘ F) := by rw [hHeat]
    _ = ∫⁻ u, g (F u) * k (F u) ∂Γ' :=
      lintegral_withDensity_eq_lintegral_mul _ (hg.comp hF) (hk.comp hF)
    _ = ∫⁻ y, g y * k y ∂Γ'.map F := (lintegral_map (hg.mul hk) hF).symm
    _ = ∫⁻ y, g y * k y ∂η.withDensity d := by
      rw [show Γ'.map F = η.withDensity d from shiftedTerminalNorm_law s hs v hv]
    _ = ∫⁻ y, d y * (g y * k y) ∂η := lintegral_withDensity_eq_lintegral_mul _ hd (hg.mul hk)
    _ = ∫⁻ y, (a y * g y)*(c y * k y) ∂η := by
      apply lintegral_congr
      intro y
      have e : d y = a y*c y := ENNReal.ofReal_mul (sq_nonneg y)
      rw [e]
      ac_rfl
    _ = ∫⁻ y, c y * k y ∂η.withDensity (fun y => a y*g y) :=
      (lintegral_withDensity_eq_lintegral_mul _ (ha.mul hg) (hc.mul hk)).symm
    _ = ∫⁻ y, c y * k y ∂Γ.map F := by
      rw [show Γ.map F = η.withDensity (fun y => a y*g y) from centeredTerminalNorm_law b hb]
    _ = _ := lintegral_map (hc.mul hk) hF

end WP.Probability.Wiener
