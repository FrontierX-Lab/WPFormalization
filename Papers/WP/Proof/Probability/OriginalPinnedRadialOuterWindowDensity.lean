import Papers.WP.Proof.Probability.OriginalPinnedRadialReverseWindow
import Papers.WP.Proof.Probability.OriginalRadialOuterWindowWeight

/-! The exact joint exterior-window density on the original pinned path. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory ProbabilityTheory WithLp
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

private abbrev Ω := RadialWienerCoordinates
private abbrev P := radialWienerCoordinatesLaw

private def endpointTime (a : ℝ≥0) : Iic a := ⟨a,mem_Iic.mpr le_rfl⟩

/-- Both physical windows of the actual compact pinned radius, with the
right one read backwards from the original terminal time. -/
def pinnedRadialOuterWindows (a s b : ℝ≥0) (B : Ω) : C(Iic a,ℝ) × C(Iic b,ℝ) :=
  (wienerPast a (pinnedRadialWiener (a+s+b) B),pinnedRadialReverseWindow (a+s) b B)

theorem measurable_pinnedRadialOuterWindows (a s b : ℝ≥0) :
    Measurable (pinnedRadialOuterWindows a s b) := by
  have hL := (measurable_wienerPast a).comp (measurable_pinnedRadialWiener (a+s+b))
  have hR : Measurable (pinnedRadialReverseWindow (a+s) b) := by
    let _ : CompactSpace (Iic b) := compact_wienerTime b
    exact ContinuousMap.measurable_iff_eval.mpr fun t =>
      (ContinuousMap.measurable_eval (a+s+b-t.val)).comp (measurable_pinnedRadialWiener (a+s+b))
  exact hL.prodMk hR

/-- The physical pair of exterior windows has its exact heat density
on the original independent radial windows. -/
theorem original_pinnedRadial_outerWindows_lintegral
    (a s b : ℝ≥0) (ha : 0 < a) (hs : 0 < s) (hb : 0 < b)
    (φ : C(Iic a,ℝ) × C(Iic b,ℝ) → ℝ≥0∞) (hφ : Measurable φ) :
    let M := radialPinningHeat (a+s+b) 0
    let f (p : C(Iic a,ℝ)) (q : C(Iic b,ℝ)) :=
      ENNReal.ofReal (radialEndpointCoefficient s (p (endpointTime a)) (q (endpointTime b)))
    (∫⁻ B, φ (pinnedRadialOuterWindows a s b B) ∂P) =
      ∫⁻ A, ∫⁻ B, M⁻¹*f (wienerPast a (radialWiener A)) (wienerPast b (radialWiener B)) *
        φ (wienerPast a (radialWiener A),wienerPast b (radialWiener B)) ∂P ∂P := by
  intro M f
  let c := a+s
  let L := restrictRadialPrefix a s
  let F (B : Ω) := restrictRadialPrefix c b (wienerCompactPinnedRadius (c+b) B)
  let Q (B : Ω) := wienerPast c (radialWiener B)
  let h (q : C(Iic c,ℝ)) := M⁻¹ * radialPinningHeat b (q (endpointTime c))
  let K (p : C(Iic a,ℝ) × ℝ) :=
    ∫⁻ q, φ (p.1,q) ∂wienerRadialWindowGivenHeight b p.2
  let H (q : C(Iic c,ℝ)) := K (L q,q (endpointTime c))
  let Ψ (p : C(Iic a,ℝ) × ℝ) := (M⁻¹ * radialPinningHeat b p.2) * K p
  have hL : Measurable L := (continuous_restrictRadialPrefix a s).measurable
  have hF : Measurable F := (continuous_restrictRadialPrefix c b).measurable.comp
    (measurable_wienerCompactPinnedRadius (c+b))
  have hQ : Measurable Q := (measurable_wienerPast c).comp measurable_radialWiener
  have hK : Measurable K := measurable_wienerRadialWindowGivenHeight_pair_lintegral b φ hφ
  have hH : Measurable H := hK.comp (hL.prodMk (ContinuousMap.measurable_eval _))
  have hΨ : Measurable Ψ := (measurable_const.mul
    ((measurable_radialPinningHeat b).comp measurable_snd)).mul hK
  have hh : Measurable h := measurable_const.mul ((measurable_radialPinningHeat b).comp
    (ContinuousMap.measurable_eval _))
  have hPair : Measurable (fun p : C(Iic c,ℝ) × C(Iic b,ℝ) => φ (L p.1,p.2)) :=
    hφ.comp ((hL.comp measurable_fst).prodMk measurable_snd)
  have hLeft (B : Ω) : L (F B) = wienerPast a (pinnedRadialWiener (a+s+b) B) := by
    unfold L F
    rw [← wienerPast_pinnedRadialWiener]
    rfl
  have hPref : P.map F = (P.map Q).withDensity h :=
    original_pinnedRadial_prefix_law c b (add_pos ha hs) hb
  calc
    _ = ∫⁻ B, H (F B) ∂P := by
      rw [show (∫⁻ B, φ (pinnedRadialOuterWindows a s b B) ∂P) =
        ∫⁻ B, φ (L (F B),pinnedRadialReverseWindow c b B) ∂P from by
          apply lintegral_congr
          intro B
          rw [hLeft] <;> rfl]
      exact original_pinnedRadial_reverseWindow_conditional c b hb
        (fun p => φ (L p.1,p.2)) hPair
    _ = ∫⁻ q, H q ∂P.map F := (lintegral_map hH hF).symm
    _ = ∫⁻ q, h q * H q ∂P.map Q := by
      rw [hPref]
      exact lintegral_withDensity_eq_lintegral_mul _ hh hH
    _ = ∫⁻ B, Ψ (wienerPast a (radialWiener B),radialWiener B c) ∂P := by
      exact lintegral_map (hh.mul hH) hQ
    _ = ∫⁻ B, (∫⁻ y in Ioi (0:ℝ),
        ENNReal.ofReal (y^2 * radialEndpointCoefficient s (radialWiener B a) y) *
          Ψ (wienerPast a (radialWiener B),y) ∂(volume : Measure ℝ)) ∂P :=
      original_radialWiener_window_gapEndpoint_lintegral a s ha hs Ψ hΨ
    _ = _ := by
      apply lintegral_congr
      intro A
      let x := radialWiener A a
      let cWeight (y : ℝ) := M⁻¹ * ENNReal.ofReal (radialEndpointCoefficient s x y)
      let qTest (q : C(Iic b,ℝ)) := φ (wienerPast a (radialWiener A),q)
      have hWeight : Measurable cWeight := by
        apply measurable_const.mul
        unfold radialEndpointCoefficient gaussianPDFReal
        fun_prop
      have hTest : Measurable qTest := hφ.comp measurable_prodMk_left
      change _ = ∫⁻ B, cWeight (radialWiener B b) * qTest (wienerPast b (radialWiener B)) ∂P
      rw [original_radialWiener_window_height_lintegral b hb cWeight hWeight qTest hTest]
      apply lintegral_congr
      intro y
      rw [ENNReal.ofReal_mul (sq_nonneg y)]
      change (ENNReal.ofReal (y^2) * ENNReal.ofReal (radialEndpointCoefficient s x y)) *
          ((M⁻¹ * radialPinningHeat b y) * K (wienerPast a (radialWiener A),y)) =
        (ENNReal.ofReal (y^2) * radialPinningHeat b y) *
          ((M⁻¹ * ENNReal.ofReal (radialEndpointCoefficient s x y)) *
            K (wienerPast a (radialWiener A),y))
      ac_rfl

end WP.Probability.Wiener
