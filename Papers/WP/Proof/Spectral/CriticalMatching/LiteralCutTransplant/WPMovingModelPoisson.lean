import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingModelTails
import Papers.WP.Proof.Probability.FactorialMomentsPositive
import Papers.WP.Proof.Probability.LawConvergenceBadEvent
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-! The one-window original model Poisson law after (K.12), from the
physical marked-tuple loss produced by the geometric isolation argument. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory Asymptotics WP.External WP.Probability
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Critical.DisjointPants WP.V5.Stage1.PantsEnergy
open scoped ENNReal NNReal _root_.Topology

/-- The actual one-threshold Poisson law of the full original moving pants
count. The remaining geometric input is the original expectation of failed
physical disjoint tuples at every fixed order, with the first order supplied
by (K.12). No moments of intersecting tuples enter this proof. -/
theorem wp_moving_model_scalar_poisson_of_retained_tuple_loss
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,uT} G H) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hLog : (fun g : ℕ => Real.log (1/cuspScale g (n g))) =o[atTop] (fun g => Real.log (g:ℝ)))
    (a : ℝ) (ha : 0 < a)
    (Gd : ∀ g, G.Moduli g (n g) (fun _ => 0) → ℕ) (hMeas : ∀ᶠ g in atTop, Measurable (Gd g))
    (hGood : ∀ᶠ g in atTop, ∀ X : G.Moduli g (n g) (fun _ => 0),
      ∃ γ : Fin (Gd g X) → H.Primitive g (n g) X,
        Function.Injective γ ∧
        (∀ i, modelEnergy (H.length (γ i)) ≤ 1/4-a*(cuspScale g (n g))^2) ∧
        (∀ i, ∃ U : Finset (Fin (n g)), H.planarSide (γ i) = some U ∧ U.card = 2) ∧
        (∀ i j, i ≠ j → T.disjoint (γ i) (γ j)))
    (hLoss : ∀ r : ℕ, 0 < r → Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      let s := edgeWaistCutoff a (cuspScale g (n g))
      ((windowCount T X s (fun _ : Fin r => Icc 0 s)-(Gd g X).descFactorial r : ℕ):ENNReal)
      ∂wpProbability G g (n g)) atTop (𝓝 0)) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g X (_ : Fin 1) => pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2))
      (productPoissonMeasure (fun _ => Real.toNNReal (edgeIntensityConstant/a))) id := by
  classical
  let μ (g : ℕ) := wpProbability G g (n g)
  let c (g : ℕ) := cuspScale g (n g)
  let s (g : ℕ) := edgeWaistCutoff a (c g)
  let t (g : ℕ) := 1/4-a*c g^2
  let Z (g : ℕ) (X : G.Moduli g (n g) (fun _=>0)) := pantsEnergyCount H X (t g)
  let D (r g : ℕ) (X : G.Moduli g (n g) (fun _=>0)) := windowCount T X (s g) (fun _ : Fin r => Icc 0 (s g))
  let κ := edgeIntensityConstant/a
  have hκ : 0 ≤ κ := by dsimp only [κ,edgeIntensityConstant]; positivity
  let rate := Real.toNNReal κ
  have hRate : (rate : ENNReal)=ENNReal.ofReal κ := rfl
  let E (g : ℕ) := {X | Z g X ≠ Gd g X}
  have hThreshold := (hc.pow 2).const_mul a
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hThreshold
  have hSmall : ∀ᶠ g in atTop, a*c g^2 < 1/4 := hThreshold.eventually (gt_mem_nhds (by norm_num))
  have hp : ∀ᶠ g in atTop, IsProbabilityMeasure (μ g) :=
    (eventually_ge_atTop (2:ℕ)).mono fun g hg => probability_all_cusps G g (n g) hg
  have hZ : ∀ᶠ g in atTop, Measurable (Z g) := by
    filter_upwards [hPos] with g hg
    exact pantsEnergyCount_measurable_below_quarter H (t g) (sub_lt_self _ (mul_pos ha (sq_pos_of_pos hg)))
  have hDom (r : ℕ) : ∀ᶠ g in atTop, ∀ X,
      Gd g X ≤ Z g X ∧ (Gd g X).descFactorial r ≤ D r g X := by
    filter_upwards [hPos,hSmall,hGood] with g hcg htg hγ X
    obtain ⟨γ,hInject,hShort,hCusp,hDis⟩ := hγ X
    exact retained_window_count_bounds T X a (c g) ha hcg htg r _ γ hInject hShort hCusp hDis
  have hMom : MixedFactorialMomentLimit μ (fun g X (_ : Fin 1) => Gd g X) (fun _ => rate) := by
    intro α
    simp only [Fin.prod_univ_one]
    let r := α 0
    change Tendsto (fun g => ∫⁻ X, ((Gd g X).descFactorial r:ENNReal) ∂μ g) atTop (𝓝 ((rate:ENNReal)^r))
    by_cases hr : r = 0
    · rw [hr,pow_zero]
      apply (tendsto_const_nhds (x:=(1:ENNReal))).congr'
      filter_upwards [hp] with g hg
      let := hg
      simp only [Nat.descFactorial_zero,Nat.cast_one,lintegral_one,measure_univ]
    have hr₀ := Nat.pos_iff_ne_zero.mpr hr
    have hFull := moving_edge_ordered_disjoint_tail_moments T MI n hc hPos hLog r a ha
      (fun _ => a) (fun _ => le_rfl)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hFull
    change Tendsto (fun g => ∫⁻ X, (D r g X:ENNReal) ∂μ g) atTop (𝓝 (ENNReal.ofReal (κ^r))) at hFull
    rw [ENNReal.ofReal_pow hκ,←hRate] at hFull
    have hLo := ENNReal.Tendsto.sub hFull (hLoss r hr₀) (Or.inr ENNReal.zero_ne_top)
    rw [tsub_zero] at hLo
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hFull
    · filter_upwards [hMeas,hDom r] with g hgm hD
      have hMeasF : Measurable (fun X => ((Gd g X).descFactorial r:ENNReal)) :=
        (measurable_of_countable fun j : ℕ => (j.descFactorial r:ENNReal)).comp hgm
      have hh := lintegral_sub_le (fun X => ((Gd g X).descFactorial r:ENNReal))
        (fun X => (D r g X:ENNReal)) hMeasF (μ:=μ g)
      have hEq (X : G.Moduli g (n g) (fun _=>0)) : (D r g X:ENNReal)-(Gd g X).descFactorial r =
          ((D r g X-(Gd g X).descFactorial r:ℕ):ENNReal) := by
        rw [ENNReal.natCast_sub]
      simp only [hEq] at hh
      exact tsub_le_iff_right.mpr (by simpa only [add_comm] using tsub_le_iff_right.mp hh)
    · filter_upwards [hDom r] with g hg
      exact lintegral_mono (fun X => Nat.cast_le.mpr (hg X).2)
  have hGoodLaw := factorial_moments_poisson_from_mixed_moments μ (fun g X (_ : Fin 1) => Gd g X) hp
    (hMeas.mono fun g hg => (Measurable.of_eval fun (_ : Fin 1) => hg).aemeasurable) (fun _ => rate) hMom
  have hBad : Tendsto (fun g => (μ g).real (E g)) atTop (𝓝 0) := by
    have hL := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hLoss 1 (by decide))
    rw [ENNReal.toReal_zero] at hL
    apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ hL
    have hFin := (hLoss 1 (by decide)).eventually (gt_mem_nhds (show (0:ENNReal)<⊤ from ENNReal.zero_lt_top))
    filter_upwards [hZ,hMeas,hPos,hSmall,hDom 1,hFin] with g hZg hGg hP hS hD hFin
    have hE : MeasurableSet (E g) := (measurableSet_eq_fun hZg hGg).compl
    have hLe : μ g (E g) ≤ ∫⁻ X, ((D 1 g X-(Gd g X).descFactorial 1:ℕ):ENNReal) ∂μ g := by
      rw [← lintegral_indicator_one hE]
      apply lintegral_mono
      intro X
      by_cases hX : X ∈ E g
      · rw [Set.indicator_of_mem hX]
        have hlt : Gd g X < Z g X := lt_of_le_of_ne (hD X).1 (Ne.symm hX)
        change (1:ENNReal) ≤ ((D 1 g X-(Gd g X).descFactorial 1:ℕ):ENNReal)
        change (1:ENNReal) ≤ ((windowCount T X (s g) (fun _ : Fin 1 => Icc 0 (s g))-
          (Gd g X).descFactorial 1:ℕ):ENNReal)
        rw [moving_edge_one_window_eq_model_count T X ha hP hS,Nat.descFactorial_one]
        exact_mod_cast (by omega : 1 ≤ Z g X-Gd g X)
      · rw [Set.indicator_of_notMem hX]
        exact bot_le
    exact ENNReal.toReal_mono hFin.ne hLe
  apply lawConverges_of_eq_off_bad_events μ (fun g X (_ : Fin 1) => Z g X) (fun g X (_ : Fin 1) => Gd g X)
    (productPoissonMeasure (fun _ => rate)) id hp
    (hZ.mono fun _ h => (Measurable.of_eval fun (_ : Fin 1) => h).aemeasurable)
    (hMeas.mono fun _ h => (Measurable.of_eval fun (_ : Fin 1) => h).aemeasurable) E
    ((hZ.and hMeas).mono fun _ h => (measurableSet_eq_fun h.1 h.2).compl)
    (Eventually.of_forall fun _ _ hX => funext fun _ => not_not.mp hX) hBad hGoodLaw

end WP.V5.Stage1.LiteralCutTransplant
