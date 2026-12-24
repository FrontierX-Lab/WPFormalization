import Papers.WP.Proof.Probability.OriginalPinnedRadialPrefix
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Exchange the two heat factors on the actual three-coordinate Wiener
increment. The Gaussian mean changes by the original incoming vector. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory ProbabilityTheory WithLp
open scoped NNReal ENNReal BigOperators

namespace WP.Probability.Wiener

private abbrev R3 := EuclideanSpace ℝ (Fin 3)
private abbrev Coordinates := Fin 3 → ℝ

private def coordinateTriple : Coordinates ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

private theorem coordinateTriple_apply (u : Coordinates) :
    coordinateTriple u = (u 0, u 1, u 2) := rfl

private theorem map_coordinateTriple (μ : Fin 3 → Measure ℝ) [∀ i, SigmaFinite (μ i)] :
    (Measure.pi μ).map coordinateTriple = (μ 0).prod ((μ 1).prod (μ 2)) := by
  let A : Coordinates ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let E : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let ν (i : Fin 2) : Measure ℝ := μ ((0 : Fin 3).succAbove i)
  let _ (i : Fin 2) : SigmaFinite (ν i) := by unfold ν; infer_instance
  have hA : (Measure.pi μ).map A = (μ 0).prod (Measure.pi ν) :=
    (measurePreserving_piFinSuccAbove μ 0).map_eq
  have hE : (Measure.pi ν).map E = (ν 0).prod (ν 1) :=
    (measurePreserving_piFinTwo ν).map_eq
  change (Measure.pi μ).map (Prod.map id E ∘ A) = _
  rw [← Measure.map_map (measurable_id.prodMap E.measurable) A.measurable, hA,
    ← Measure.map_prod_map _ _ measurable_id E.measurable, Measure.map_id, hE] <;> rfl

private theorem map_withDensity_comp_measurableEquiv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β) (μ : Measure α)
    {f : β → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ e)).map e = (μ.map e).withDensity f := by
  ext1 S hS
  rw [Measure.map_apply e.measurable hS, withDensity_apply _ (e.measurable hS),
    withDensity_apply _ hS]
  exact (setLIntegral_map hS hf e.measurable).symm

private def tripleGaussianPDF (m : Coordinates) (T : ℝ≥0) (u : Coordinates) : ℝ≥0∞ :=
  gaussianPDF (m 0) T (u 0) * (gaussianPDF (m 1) T (u 1) * gaussianPDF (m 2) T (u 2))

private theorem measurable_tripleGaussianPDF (m : Coordinates) (T : ℝ≥0) :
    Measurable (tripleGaussianPDF m T) :=
  ((measurable_gaussianPDF _ _).comp (measurable_pi_apply 0)).mul
    (((measurable_gaussianPDF _ _).comp (measurable_pi_apply 1)).mul
      ((measurable_gaussianPDF _ _).comp (measurable_pi_apply 2)))

private abbrev coordinateVolume : Measure Coordinates :=
  Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))

private theorem pi_gaussianReal_withDensity (m : Coordinates) (T : ℝ≥0) (hT : 0 < T) :
    Measure.pi (fun i => gaussianReal (m i) T) =
      coordinateVolume.withDensity (tripleGaussianPDF m T) := by
  let q (p : ℝ × (ℝ × ℝ)) : ℝ≥0∞ :=
    gaussianPDF (m 0) T p.1 * (gaussianPDF (m 1) T p.2.1 * gaussianPDF (m 2) T p.2.2)
  have hq : Measurable q :=
    ((measurable_gaussianPDF _ _).comp measurable_fst).mul
      (((measurable_gaussianPDF _ _).comp measurable_snd.fst).mul
        ((measurable_gaussianPDF _ _).comp measurable_snd.snd))
  have hComp : tripleGaussianPDF m T = q ∘ coordinateTriple := by
    funext u
    rw [Function.comp_apply, coordinateTriple_apply] <;> rfl
  have hq12 : Measurable (fun p : ℝ × ℝ =>
      gaussianPDF (m 1) T p.1 * gaussianPDF (m 2) T p.2) :=
    ((measurable_gaussianPDF _ _).comp measurable_fst).mul
      ((measurable_gaussianPDF _ _).comp measurable_snd)
  apply coordinateTriple.measurableEmbedding.map_injective
  rw [map_coordinateTriple, hComp, map_withDensity_comp_measurableEquiv _ _ hq,
    map_coordinateTriple]
  simp_rw [gaussianReal_of_var_ne_zero _ hT.ne']
  rw [prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    prod_withDensity (measurable_gaussianPDF _ _) hq12]

private theorem radialPinningHeat_coordinate_density (T : ℝ≥0) (hT : 0 < T)
    (m u : Coordinates) :
    radialPinningHeat T ‖(toLp 2 (fun i => u i - m i) : R3)‖ =
      ENNReal.ofReal (4 * Real.pi) * tripleGaussianPDF m T u := by
  let a (i : Fin 3) : ℝ := u i - m i
  let r : ℝ := ‖(toLp 2 a : R3)‖
  let c : ℝ := (Real.sqrt (2 * Real.pi * (T : ℝ)))⁻¹
  let E (x : ℝ) : ℝ := Real.exp (-x^2 / (2 * (T : ℝ)))
  have hTreal : 0 < (T : ℝ) := by exact_mod_cast hT
  have hc : 0 ≤ c := by unfold c; positivity
  have hcc : c * c = (2 * Real.pi * (T : ℝ))⁻¹ := by
    unfold c
    rw [← mul_inv, ← pow_two, Real.sq_sqrt (by positivity)]
  have hr : r^2 = a 0^2 + a 1^2 + a 2^2 := by
    dsimp only [r]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hExp : E r = E (a 0) * (E (a 1) * E (a 2)) := by
    unfold E
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hr]
    ring
  have hCoeff : 2 / (T : ℝ) = (4 * Real.pi) * (c * c) := by
    rw [hcc]
    field_simp [ne_of_gt Real.pi_pos, hTreal.ne'] <;> ring
  have hPos (x : ℝ) : 0 ≤ c * E x := mul_nonneg hc (Real.exp_pos _).le
  change ENNReal.ofReal ((2/(T:ℝ)) * (c * Real.exp (-(0-r)^2/(2*(T:ℝ))))) =
    ENNReal.ofReal (4 * Real.pi) *
      (ENNReal.ofReal (c * E (a 0)) *
        (ENNReal.ofReal (c * E (a 1)) * ENNReal.ofReal (c * E (a 2))))
  rw [zero_sub, neg_sq]
  change ENNReal.ofReal ((2/(T:ℝ)) * (c * E r)) = _
  rw [← ENNReal.ofReal_mul (hPos (a 1)), ← ENNReal.ofReal_mul (hPos (a 0)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi)]
  congr 1
  rw [hExp, hCoeff]
  ring

/-- Exchange the incoming centered Gaussian increment and the heat weight
for pinning at zero, on the same three coordinate values. -/
theorem gaussianCoordinate_heatWeight_comm
    (b s : ℝ≥0) (hb : 0 < b) (hs : 0 < s) (v : R3) :
    (Measure.pi (fun _ : Fin 3 => gaussianReal 0 b)).withDensity
        (fun u : Coordinates => radialPinningHeat s ‖v + toLp 2 u‖) =
      (Measure.pi (fun i : Fin 3 => gaussianReal (-(ofLp v i)) s)).withDensity
        (fun u : Coordinates => radialPinningHeat b ‖(toLp 2 u : R3)‖) := by
  let m (i : Fin 3) : ℝ := -(ofLp v i)
  let G := tripleGaussianPDF (fun _ => 0) b
  let H := tripleGaussianPDF m s
  let c := ENNReal.ofReal (4 * Real.pi)
  have hG : Measurable G := measurable_tripleGaussianPDF _ _
  have hH : Measurable H := measurable_tripleGaussianPDF _ _
  have hsWeight (u : Coordinates) : radialPinningHeat s ‖v + toLp 2 u‖ = c * H u := by
    have hVec : (toLp 2 (fun i => u i - m i) : R3) = v + toLp 2 u := by
      ext i
      change u i - (-(ofLp v) i) = (ofLp v) i + u i
      ring
    rw [← hVec]
    exact radialPinningHeat_coordinate_density s hs m u
  have hbWeight (u : Coordinates) : radialPinningHeat b ‖(toLp 2 u : R3)‖ = c * G u := by
    simpa only [sub_zero] using radialPinningHeat_coordinate_density b hb (fun _ => 0) u
  simp_rw [hsWeight, hbWeight]
  rw [pi_gaussianReal_withDensity (fun _ => 0) b hb, pi_gaussianReal_withDensity m s hs]
  change (coordinateVolume.withDensity G).withDensity ((fun _ : Coordinates => c) * H) =
    (coordinateVolume.withDensity H).withDensity ((fun _ : Coordinates => c) * G)
  rw [← withDensity_mul coordinateVolume hG (measurable_const.mul hH),
    ← withDensity_mul coordinateVolume hH (measurable_const.mul hG)]
  congr 1
  funext u
  change G u * (c * H u) = H u * (c * G u)
  ac_rfl

end WP.Probability.Wiener
