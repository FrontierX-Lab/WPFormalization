import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiOuterGerm

/-! Detect the modulus of the central derivative from inner and outer samples. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

local notation "𝔻₀" => ball (0 : ℂ) 1
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {H : E → ℂ → ℂ} {μ : E → Coeff} {r : ℝ}

def reciprocal (F : ℂ → ℂ) (z : ℂ) := turn (scale F * F (turn z))

theorem scale_ne {F : ℂ → ℂ} {ν : Coeff} (h : diskSolution F ν r) : scale F ≠ 0 :=
  (map_ne_zero conj).mpr h.2.2.2.2.1

theorem reciprocal_eq {F : ℂ → ℂ} {ν : Coeff} {z : ℂ}
    (h : diskSolution F ν r) (hz : 1 < ‖z‖) :
    scale F * double F z = (↑(‖scale F‖ ^ 2) : ℂ) * reciprocal F z := by
  rw [double, ite_eq_right hz.not_gt, ← normSq_eq_norm_sq, ← mul_conj, reciprocal]
  simp only [turn, map_mul, mul_inv]
  have ht := (map_ne_zero conj).mpr (scale_ne h)
  rw [mul_assoc, ← mul_assoc (conj (scale F)), mul_inv_cancel₀ ht, one_mul]

theorem reciprocal_ne {F : ℂ → ℂ} {ν : Coeff} {a b : ℂ} (h : diskSolution F ν r)
    (ha : 1 < ‖a‖) (hb : 1 < ‖b‖) (hn : a ≠ b) : reciprocal F a ≠ reciprocal F b := by
  have hs := scale_ne h
  obtain ⟨_, h₀, _, _, _, u, hu⟩ := h
  have ht : Function.Injective turn := Function.LeftInverse.injective turn_turn
  intro e
  exact hn (ht (univalent hu (turn_small ha) (turn_small hb) (mul_left_cancel₀ hs (ht e))))

theorem reciprocal_analytic (hμ : AnalyticAt ℝ μ x) (h₀ : μ x = 0) (hr : 0 < r)
    (hs : ∀ᶠ y in 𝓝 x, ∀ᵐ z, z ∈ ball (0 : ℂ) r → μ y z = 0)
    (h : ∀ᶠ y in 𝓝 x, diskSolution (H y) (μ y) r)
    {z : ℂ} (hz : 1 + r⁻¹ < ‖z‖) :
    AnalyticAt ℝ (fun y => reciprocal (H y) z) x := by
  have hk {a : ℂ} (ha : a ∈ ball (0 : ℂ) r) :
      ∀ᶠ v : E × ℂ in 𝓝 (x, a), DifferentiableAt ℂ (H v.1) v.2 := by
    filter_upwards [continuousAt_fst.eventually h,
      continuousAt_snd.eventually (isOpen_ball.eventually_mem ha)] with v hv hv'
    exact hv.2.2.2.1 _ hv'
  have ht : 1 < ‖z‖ := by linarith [inv_pos.mpr hr]
  have ha : turn z ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_turn, inv_lt_comm₀ (zero_lt_one.trans ht) hr]
    linarith
  have he : AnalyticAt ℝ (fun y => scale (H y) * H y (turn z)) x := by
    apply (scaled_difference hμ h₀ hr hs h (by norm_num : ‖(0 : ℂ)‖ < 1)
      (mem_ball_zero_iff.mp (turn_small ht)) (hk (mem_ball_self hr)) (hk ha)).congr
    filter_upwards [h] with y hy
    rw [hy.2.1, sub_zero]
  have hn := scale_ne h.self_of_nhds
  obtain ⟨_, hx, _, _, _, u, hu⟩ := h.self_of_nhds
  exact ((conjCLE.toContinuousLinearMap.analyticAt _).comp he).inv
    ((map_ne_zero conj).mpr (mul_ne_zero hn (away hu hx ht)))

end WP.Analysis.PlanarRegularity.Beltrami
