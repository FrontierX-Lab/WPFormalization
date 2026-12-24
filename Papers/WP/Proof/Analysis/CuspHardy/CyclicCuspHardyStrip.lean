import Papers.WP.Proof.Analysis.CuspHardy.SharpUnitStrip

/-! Sharp vertical Hardy control over a horizontal region of any width. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace WP.V5.Spectral.CuspHardy

/-- The vertical estimate is unchanged for a full real line or any finite
period along the horizontal axis. -/
theorem complex_cusp_hardy_on_horizontal_region_at_height
    (X : Set ℝ) (a : ℝ) (ha : 0 < a)
    (f fp : ℝ × ℝ → ℂ)
    (hDeriv : ∀ x y : ℝ, a ≤ y → HasDerivAt (fun z : ℝ => f (x,z)) (fp (x,y)) y)
    (hCont : ∀ x : ℝ, ContinuousOn (fun y : ℝ => fp (x,y)) (Ici a))
    (hM : IntegrableOn (fun p : ℝ × ℝ => ‖f p‖ ^ 2 / p.2 ^ 2)
      (X ×ˢ Ioi a) (volume.prod volume))
    (hE : IntegrableOn (fun p : ℝ × ℝ => ‖fp p‖ ^ 2)
      (X ×ˢ Ioi a) (volume.prod volume)) :
    (∫ p in X ×ˢ Ioi (2 * a), ‖f p‖ ^ 2 / p.2 ^ 2 ∂volume.prod volume) ≤
      4 * (∫ p in X ×ˢ Ioi a, ‖fp p‖ ^ 2 ∂volume.prod volume) +
      4 * (∫ p in X ×ˢ Ioc a (2 * a), ‖f p‖ ^ 2 / p.2 ^ 2 ∂volume.prod volume) := by
  let Y := Ioi a
  let T := Ioi (2 * a)
  let B := Ioc a (2 * a)
  let F (p : ℝ × ℝ) := ‖f p‖ ^ 2 / p.2 ^ 2
  let E (p : ℝ × ℝ) := ‖fp p‖ ^ 2
  have hT : IntegrableOn F (X ×ˢ T) (volume.prod volume) :=
    hM.mono_set (prod_mono_right (fun (y : ℝ) (h : y ∈ T) => show y ∈ Y from (show a < 2 * a by linarith).trans h))
  have hB : IntegrableOn F (X ×ˢ B) (volume.prod volume) :=
    hM.mono_set (prod_mono_right Ioc_subset_Ioi_self)
  have hFM : Integrable F ((volume.restrict X).prod (volume.restrict Y)) := by
    rw [Measure.prod_restrict]
    exact hM
  have hFE : Integrable E ((volume.restrict X).prod (volume.restrict Y)) := by
    rw [Measure.prod_restrict]
    exact hE
  have hFT : Integrable F ((volume.restrict X).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict]
    exact hT
  have hFB : Integrable F ((volume.restrict X).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    exact hB
  rw [setIntegral_prod _ hT, setIntegral_prod _ hE, setIntegral_prod _ hB]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    (hFE.integral_prod_left.const_mul 4) (hFB.integral_prod_left.const_mul 4)]
  apply integral_mono_ae hFT.integral_prod_left
    ((hFE.integral_prod_left.const_mul 4).add (hFB.integral_prod_left.const_mul 4))
  filter_upwards [hFM.prod_right_ae, hFE.prod_right_ae] with x hx₁ hx₂
  exact complex_cusp_hardy_with_annular_mass_at_height a ha (fun y => f (x,y)) (fun y => fp (x,y))
    (hDeriv x) (hCont x) hx₁ hx₂

end WP.V5.Spectral.CuspHardy
