import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualOrderedScalarConjugation
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevOrderedDerivatives
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualGlobalStokesConnection

/-! Analytic reflection of the original pair and its derivative on the physical ray. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set PainleveBorel PainleveKapaevActual
open scoped Topology ComplexConjugate

private theorem orderedDeformation_punctured_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto kapaevOrderedDeformation (𝓝[≠] a) (𝓝[≠] kapaevOrderedDeformation a) := by
  have hC : Continuous kapaevOrderedDeformation := by unfold kapaevOrderedDeformation; fun_prop
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨hC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  have hPos : ∀ᶠ b : ℝ in 𝓝 a, 0 < b := Ioi_mem_nhds ha
  filter_upwards [self_mem_nhdsWithin, hPos.filter_mono nhdsWithin_le_nhds] with b hb hb₀
  intro hEq
  have he : kapaevOrderedDeformation b = kapaevOrderedDeformation a := hEq
  have haReal (u : ℝ) : kapaevOrderedDeformation u = ((-6 * u ^ 2 : ℝ) : ℂ) := by
    simp only [kapaevOrderedDeformation, ofReal_mul, ofReal_neg, ofReal_ofNat, ofReal_pow]
  rw [haReal, haReal] at he
  have hReal : -6 * b ^ 2 = -6 * a ^ 2 := ofReal_injective he
  have hSq : b ^ 2 = a ^ 2 := by linarith only [hReal]
  have hProd : (b - a) * (b + a) = 0 := by rw [sub_mul, mul_add, mul_add]; nlinarith only [hSq]
  rcases mul_eq_zero.mp hProd with hSub | hAdd
  · exact hb (sub_eq_zero.mp hSub)
  · exact (add_pos hb₀ ha).ne' hAdd

/-- The conjugate physical scalars have conjugate derivatives for all sufficiently large scales. -/
theorem eventually_actualKapaevOrdered_derivative_conj : ∀ᶠ a : ℝ in atTop,
    deriv (actualKapaevY 0) (kapaevOrderedDeformation a) =
      conj (deriv (actualKapaevY (-1)) (kapaevOrderedDeformation a)) := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp eventually_actualKapaevOrderedY_conj
  filter_upwards [eventually_gt_atTop (max R 0), eventually_actualKapaevOrdered_regular] with a ha hReg
  have ha₀ : 0 < a := lt_of_le_of_lt (le_max_right _ _) ha
  let x := kapaevOrderedDeformation a
  let f := actualKapaevY 0
  let g := actualKapaevY (-1)
  let G (z : ℂ) := conj (g (conj z))
  have hxReal : conj x = x := by simp only [x, kapaevOrderedDeformation, map_neg, map_mul,
    map_pow, map_ofNat, conj_ofReal]
  let U := (conj : ℂ → ℂ) ⁻¹' actualKapaevRegularSet (-1)
  have hU : IsOpen U := (actualKapaevRegularSet_isOpen (-1)).preimage Complex.continuous_conj
  have hGU : AnalyticOnNhd ℂ G U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro w hw
    have hG := (actualKapaevY_analytic_iff (-1) (conj w)).mpr hw
    exact (hasDerivAt_conj_reflection hG.differentiableAt.hasDerivAt).differentiableAt.differentiableWithinAt
  have hxU : x ∈ U := by change conj x ∈ actualKapaevRegularSet (-1); rw [hxReal]; exact hReg.2
  have hf : AnalyticAt ℂ f x := (actualKapaevY_analytic_iff 0 x).mpr hReg.1
  have hEq : ∀ᶠ b in 𝓝[≠] a, f (kapaevOrderedDeformation b) = G (kapaevOrderedDeformation b) := by
    have haR := lt_of_le_of_lt (le_max_left _ _) ha
    have hTail : ∀ᶠ b : ℝ in 𝓝 a, R < b := Ioi_mem_nhds haR
    filter_upwards [hTail.filter_mono nhdsWithin_le_nhds] with b hb
    have hbR : R < b := hb
    have hbReal : conj (kapaevOrderedDeformation b) = kapaevOrderedDeformation b := by
      simp only [kapaevOrderedDeformation, map_neg, map_mul, map_pow, map_ofNat, conj_ofReal]
    unfold G
    rw [hbReal]
    exact hR b hbR.le
  have hFreq : ∃ᶠ w in 𝓝[≠] x, f w = G w :=
    (orderedDeformation_punctured_tendsto ha₀).frequently (p := fun w : ℂ => f w = G w)
      hEq.frequently
  have hLocal : f =ᶠ[𝓝 x] G := (hf.frequently_eq_iff_eventually_eq (hGU _ hxU)).mp hFreq
  have hd := (actualKapaevY_analytic_iff (-1) x).mpr hReg.2
  have hReflected := hasDerivAt_conj_reflection (z := x)
    (show HasDerivAt g (deriv g x) (conj x) by rw [hxReal]; exact hd.differentiableAt.hasDerivAt)
  exact hLocal.deriv_eq.trans hReflected.deriv

end WP.Analysis.PainleveKapaevSaddleActual
