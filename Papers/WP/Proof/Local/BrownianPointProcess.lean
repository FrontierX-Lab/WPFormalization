import Papers.WP.Proof.Local.BrownianDynkin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Papers.WP.Proof.Local.ConformalWitness.NativeBrownianCriterion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
Bounded continuous observables on the path space of the original quotient.
Right derivatives of expectations on every history event suffice for the
full continuous-time martingale problem with the natural filtration.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology ContDiff Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ]

local notation "Q" => OrbitSurface Γ
local notation "Ω" => NativeBrownianPath Γ

local instance : MeasurableSpace Ω := borel Ω
local instance : BorelSpace Ω := ⟨rfl⟩

namespace BrownianEstimates

omit [DiscreteTopology Γ] in
theorem continuous_path_expectation (ν : Measure Ω) [IsFiniteMeasure ν]
    {g : Q → ℝ} (hg : Continuous g) (hb : ∃ C, ∀ q, ‖g q‖ ≤ C) :
    Continuous (fun r : ℝ => ∫ w, g (w r.toNNReal) ∂ν) := by
  obtain ⟨C, hC⟩ := hb
  refine continuous_of_dominated (F := fun r : ℝ => fun w : Ω => g (w r.toNNReal))
    (fun r => (eval_int ν hg ⟨C, hC⟩ r.toNNReal).aestronglyMeasurable)
    (fun _ => Eventually.of_forall (fun _ => hC _)) (integrable_const C) ?_
  exact Eventually.of_forall fun w =>
    hg.comp (w.continuous.comp (show Continuous Real.toNNReal by fun_prop))

theorem bounded_joint_integrable (ν : Measure Ω) [IsFiniteMeasure ν]
    {g : Q → ℝ} (hg : Continuous g) (hb : ∃ C, ∀ q, ‖g q‖ ≤ C) (a b : ℝ≥0) :
    Integrable (fun p : Ω × ℝ => g (p.1 p.2.toNNReal))
      (ν.prod (volume.restrict (Ioc (a : ℝ) b))) := by
  obtain ⟨C, hC⟩ := hb
  have hc : Continuous (fun p : Ω × ℝ => g (p.1 p.2.toNNReal)) :=
    hg.comp (continuous_fst.eval ((show Continuous Real.toNNReal by fun_prop).comp continuous_snd))
  refine Integrable.mono' (integrable_const
    (μ := ν.prod (volume.restrict (Ioc (a : ℝ) b))) C) ?_ (Eventually.of_forall fun _ => hC _)
  exact hc.aestronglyMeasurable

theorem occupation_integrable (ν : Measure Ω) [IsFiniteMeasure ν]
    {g : Q → ℝ} (hg : Continuous g) (hb : ∃ C, ∀ q, ‖g q‖ ≤ C)
    {a b : ℝ≥0} (hab : a ≤ b) : Integrable (occupation g a b) ν := by
  unfold occupation
  simp_rw [intervalIntegral.integral_of_le (show (a : ℝ) ≤ b from hab)]
  exact (bounded_joint_integrable ν hg hb a b).integral_prod_left

theorem occupation_adapted {g : Q → ℝ} (hg : Continuous g) (a : ℝ≥0) :
    StronglyMeasurable[nativeBrownianFiltration Γ a] (occupation g 0 a) := by
  let f := fun r : ℝ => fun w : Ω => g (w (min a r.toNNReal))
  have hc (w : Ω) : Continuous (fun r => f r w) :=
    hg.comp (w.continuous.comp (continuous_const.min (show Continuous Real.toNNReal by fun_prop)))
  have hm (r : ℝ) : StronglyMeasurable[nativeBrownianFiltration Γ a] (f r) := by
    have h : StronglyMeasurable[nativeBrownianFiltration Γ (min a r.toNNReal)] (f r) :=
      (hg.measurable.comp (eval_measurable _)).stronglyMeasurable
    exact h.mono ((nativeBrownianFiltration Γ).mono (min_le_left _ _))
  have he : occupation g 0 a = fun w : Ω => ∫ r in Ioc (0 : ℝ) a, f r w := by
    funext w
    unfold occupation
    rw [NNReal.coe_zero, intervalIntegral.integral_of_le a.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro r hr
    have hle : r.toNNReal ≤ a := by simpa using Real.toNNReal_mono hr.2
    simp only [f, min_eq_right hle]
  rw [he]
  let : MeasurableSpace Ω := nativeBrownianFiltration Γ a
  exact (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hc hm).integral_prod_left

theorem occupation_of_rightDerivative (ν : Measure Ω) [IsFiniteMeasure ν]
    {v G : Q → ℝ} (hv : Continuous v) (hG : Continuous G)
    (hbv : ∃ C, ∀ q, ‖v q‖ ≤ C) (hbG : ∃ C, ∀ q, ‖G q‖ ≤ C)
    {a b : ℝ≥0} (hab : a ≤ b)
    (hd : ∀ t : ℝ, (a : ℝ) ≤ t → HasDerivWithinAt
      (fun r : ℝ => ∫ w, v (w r.toNNReal) ∂ν)
      (∫ w, G (w t.toNNReal) ∂ν) (Ici t) t) :
    (∫ w, v (w b) ∂ν) - (∫ w, v (w a) ∂ν) = ∫ w, occupation G a b w ∂ν := by
  have h' : (a : ℝ) ≤ b := hab
  have hi := (continuous_path_expectation ν hG hbG).intervalIntegrable (μ := volume)
    (a : ℝ) b
  have hft := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (continuous_path_expectation ν hv hbv).continuousOn
    (fun t ht => (hd t (by simpa [min_eq_left h'] using ht.1.le)).mono Ioi_subset_Ici_self) hi
  simp only [Real.toNNReal_coe] at hft
  rw [← hft, intervalIntegral.integral_of_le h']
  unfold occupation
  simp_rw [intervalIntegral.integral_of_le h']
  exact (integral_integral_swap (f := fun (w : Ω) (r : ℝ) => G (w r.toNNReal))
    (bounded_joint_integrable ν hG hbG a b)).symm

/-- A martingale for the uncompleted natural filtration, with explicit
integrability as in the definition of the original Brownian law. -/
theorem martingale_of_rightDerivative (ν : Measure Ω) [IsProbabilityMeasure ν]
    {v G : Q → ℝ} (hv : Continuous v) (hG : Continuous G)
    (hbv : ∃ C, ∀ q, ‖v q‖ ≤ C) (hbG : ∃ C, ∀ q, ‖G q‖ ≤ C)
    (hd : ∀ s : ℝ≥0, ∀ A : Set Ω, MeasurableSet[nativeBrownianFiltration Γ s] A →
      ∀ t : ℝ, (s : ℝ) ≤ t → HasDerivWithinAt
        (fun r : ℝ => ∫ w in A, v (w r.toNNReal) ∂ν)
        (∫ w in A, G (w t.toNNReal) ∂ν) (Ici t) t) :
    let M := fun (t : ℝ≥0) (w : Ω) => v (w t) - ∫ r in (0 : ℝ)..(t : ℝ), G (w r.toNNReal)
    Martingale M (nativeBrownianFiltration Γ) ν ∧ ∀ t, Integrable (M t) ν := by
  let M := fun (t : ℝ≥0) (w : Ω) => v (w t) - occupation G 0 t w
  have ha : StronglyAdapted (nativeBrownianFiltration Γ) M := by
    intro t
    exact (hv.measurable.comp (eval_measurable t)).stronglyMeasurable.sub (occupation_adapted hG t)
  have hj (t : ℝ≥0) := occupation_integrable ν hG hbG (show 0 ≤ t from bot_le)
  have hi (t : ℝ≥0) : Integrable (M t) ν := (eval_int ν hv hbv t).sub (hj t)
  refine ⟨⟨ha, ?_⟩, hi⟩
  intro s t hst
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((nativeBrownianFiltration Γ).le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (ha s).aestronglyMeasurable
  intro A hA _
  have he := occupation_of_rightDerivative (ν.restrict A) hv hG hbv hbG hst (hd s A hA)
  have ht : (∫ w in A, occupation G 0 t w ∂ν) =
      (∫ w in A, occupation G 0 s w ∂ν) + (∫ w in A, occupation G s t w ∂ν) := by
    rw [← integral_add (hj s).integrableOn (occupation_integrable ν hG hbG hst).integrableOn]
    simp_rw [occ_add hG]
  change (∫ w in A, M s w ∂ν) = (∫ w in A, M t w ∂ν)
  unfold M
  rw [integral_sub (eval_int ν hv hbv s).integrableOn (hj s).integrableOn,
    integral_sub (eval_int ν hv hbv t).integrableOn (hj t).integrableOn]
  linarith

end BrownianEstimates

/-- Construct the original Brownian law on infinite-lifetime paths.
The derivative is required only at the current time of the event. -/
def NativeBrownianLaw.of_rightDerivative (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ]
    (paths : OrbitSurface Γ → Measure (NativeBrownianPath Γ))
    (hProb : ∀ o, IsProbabilityMeasure (paths o))
    (hInitial : ∀ o, ∀ᵐ w ∂paths o, w 0 = o)
    (hd : ∀ v : OrbitSurface Γ → ℝ,
      ∀ hv : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ v) (z : ℂ),
      HasCompactSupport v → ∀ o : OrbitSurface Γ, ∀ s : ℝ≥0, ∀ A : Set (NativeBrownianPath Γ),
      MeasurableSet[nativeBrownianFiltration Γ s] A →
        HasDerivWithinAt (fun r : ℝ => ∫ w in A, v (w r.toNNReal) ∂paths o)
          (∫ w in A, nativeBrownianGenerator Γ v hv (w s) ∂paths o) (Ici (s : ℝ)) (s : ℝ)) :
    NativeBrownianLaw Γ where
  paths := paths
  isProbability := hProb
  initial := hInitial
  martingaleProblem := by
    intro v hv hs o
    have := hProb o
    have hc : Continuous v := by
      apply (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.continuous_iff.mpr
      have he : v ∘ OrbitSurface.projection Γ =
          realComplexLift Γ v ∘ UpperHalfPlane.coe := by
        funext z
        exact (realComplexLift_projection Γ v z).symm
      rw [he]
      exact continuous_iff_continuousAt.mpr fun z =>
        (hv z).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
    have hg := nativeBrownianGenerator_continuous Γ v hv
    apply BrownianEstimates.martingale_of_rightDerivative (paths o) hc hg
      (hs.exists_bound_of_continuous hc)
      ((brownian_generator_support Γ v hv hs).exists_bound_of_continuous hg)
    intro s A hA t ht
    have hst : s ≤ t.toNNReal := by simpa using Real.toNNReal_mono ht
    have H := hd v hv hs o t.toNNReal A ((nativeBrownianFiltration Γ).mono hst _ hA)
    simpa only [Real.coe_toNNReal _ (s.coe_nonneg.trans ht)] using H

end WP.V5.Local.ConformalWitness.AnchoredHull

end

/-! Right differentiability of event-weighted Markov expectations.
The initial state may live upstairs while the filtration sees only
the projected trajectory. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology ContDiff Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ]

local notation "Q" => OrbitSurface Γ
local notation "Ω" => NativeBrownianPath Γ

local instance : MeasurableSpace Ω := borel Ω
local instance : BorelSpace Ω := ⟨rfl⟩

namespace BrownianEstimates

private theorem right_derivative_integral {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    (μ : Measure X) [IsFiniteMeasure μ] {x : X → E} (hx : Measurable x)
    {P : ℝ≥0 → E → ℝ} (hP : ∀ h, Measurable (P h))
    {V G : E → ℝ} (h0 : ∀ z, P 0 z = V z) (hb : ∃ C, ∀ z, ‖V z‖ ≤ C)
    (hd : ∀ z, HasDerivWithinAt (fun h : ℝ => P h.toNNReal z) (G z) (Ici 0) 0)
    (hC : ∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ z, ‖P h.toNNReal z - V z‖ ≤ h * C)
    {F : ℝ → ℝ} {s : ℝ}
    (hF : ∀ h : ℝ≥0, F (s + h) = ∫ p, P h (x p) ∂μ) :
    HasDerivWithinAt F (∫ p, G (x p) ∂μ) (Ici s) s := by
  obtain ⟨C, hC⟩ := hC
  obtain ⟨B, hB⟩ := hb
  have hv : Measurable V := (show P 0 = V from funext h0) ▸ hP 0
  let D := fun (h : ℝ) (p : X) => (P h.toNNReal (x p) - V (x p)) / h
  have hm (h : ℝ) : Measurable (D h) :=
    (((hP _).comp hx).sub (hv.comp hx)).div_const _
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h ≤ 1 :=
    (eventually_mem_nhdsWithin.and
      ((eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
        nhdsWithin_le_nhds)).mono fun _ h => ⟨h.1, h.2.le⟩
  have hdom : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᵐ p ∂μ, ‖D h p‖ ≤ C := by
    filter_upwards [hsmall] with h hh
    refine Eventually.of_forall fun p => ?_
    unfold D
    rw [norm_div, Real.norm_eq_abs h, abs_of_pos hh.1, div_le_iff₀ hh.1, mul_comm C]
    exact hC h hh.1 hh.2 _
  have hlim (p : X) : Tendsto (fun h => D h p) (𝓝[>] 0) (𝓝 (G (x p))) := by
    have he := (hasDerivWithinAt_iff_tendsto_slope'
      (show (0 : ℝ) ∉ Ioi 0 by simp)).mp
      ((hd (x p)).mono Ioi_subset_Ici_self)
    refine he.congr' (Eventually.of_forall fun h => ?_)
    simp only [slope_def_field, Real.toNNReal_zero, h0, sub_zero, D]
  have hi := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := D)
    (f := fun p => G (x p)) (fun _ => C)
    (Eventually.of_forall fun h => (hm h).aestronglyMeasurable) hdom (integrable_const _)
    (Eventually.of_forall hlim)
  have hshift : Tendsto (fun t : ℝ => t - s) (𝓝[>] s) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] s) (𝓝 s) :=
        tendsto_id.mono_right nhdsWithin_le_nhds
      simpa only [sub_self] using ht.sub_const s
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact show 0 < t - s from sub_pos.mpr (show s < t from ht)
  apply hasDerivWithinAt_Ioi_iff_Ici.mp
  apply (hasDerivWithinAt_iff_tendsto_slope' (show s ∉ Ioi s from lt_irrefl s)).mpr
  refine (hi.comp hshift).congr' ?_
  filter_upwards [hshift.eventually hsmall] with t ht
  let h := t - s
  have hFs : F s = ∫ p, V (x p) ∂μ := by simpa only [NNReal.coe_zero, add_zero, h0] using hF 0
  have hFt : F t = ∫ p, P h.toNNReal (x p) ∂μ := by
    simpa only [Real.coe_toNNReal _ ht.1.le, show s + (t - s) = t by ring] using
      hF (t - s).toNNReal
  have iv : Integrable (fun p => V (x p)) μ := by
    refine Integrable.mono' (integrable_const (μ := μ) B) (hv.comp hx).aestronglyMeasurable ?_
    exact Eventually.of_forall fun _ => hB _
  have ip : Integrable (fun p => P h.toNNReal (x p)) μ := by
    refine Integrable.mono' (integrable_const (μ := μ) (B + h * C))
      ((hP _).comp hx).aestronglyMeasurable ?_
    refine Eventually.of_forall fun p => ?_
    exact (norm_le_norm_add_norm_sub' _ (V (x p))).trans
      (add_le_add (hB _) (hC h ht.1 ht.2 _))
  change (∫ p, D h p ∂μ) = slope F s t
  unfold D
  rw [slope_def_field, hFs, hFt, integral_div, integral_sub ip iv]

/-- Markov integral identities for nonnegative time increments give the
needed right derivative on a fixed history event of the quotient. -/
theorem rightDerivative_of_markov {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {trajectory : X → Ω} (htr : Measurable trajectory)
    {point : X → ℝ≥0 → ℍ} (hp : ∀ t, Measurable fun p => point p t)
    (hπ : ∀ p t, OrbitSurface.projection Γ (point p t) = trajectory p t)
    {v G : Q → ℝ} (hv : Continuous v) (hg : Continuous G) (hb : ∃ C, ∀ q, ‖v q‖ ≤ C)
    {P : ℝ≥0 → ℍ → ℝ} (hP : ∀ h, Measurable (P h))
    (h0 : ∀ z, P 0 z = v (OrbitSurface.projection Γ z))
    (hd : ∀ z, HasDerivWithinAt (fun h : ℝ => P h.toNNReal z)
      (G (OrbitSurface.projection Γ z)) (Ici 0) 0)
    (hC : ∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ z, ‖P h.toNNReal z - v (OrbitSurface.projection Γ z)‖ ≤ h * C)
    {s : ℝ≥0} {A : Set Ω} (hA : MeasurableSet[nativeBrownianFiltration Γ s] A)
    (hMarkov : ∀ h : ℝ≥0,
      (∫ p in trajectory ⁻¹' A, v (trajectory p (s + h)) ∂μ) =
        ∫ p in trajectory ⁻¹' A, P h (point p s) ∂μ) :
    HasDerivWithinAt (fun r : ℝ => ∫ w in A, v (w r.toNNReal) ∂μ.map trajectory)
      (∫ w in A, G (w s) ∂μ.map trajectory) (Ici (s : ℝ)) s := by
  have ha := (nativeBrownianFiltration Γ).le s _ hA
  have he : (∫ w in A, G (w s) ∂μ.map trajectory) =
      ∫ p in trajectory ⁻¹' A, G (OrbitSurface.projection Γ (point p s)) ∂μ := by
    rw [setIntegral_map (μ := μ) (f := fun w : Ω => G (w s)) ha
      (hg.comp (continuous_eval_const s)).aestronglyMeasurable
      htr.aemeasurable]
    simp_rw [hπ]
  rw [he]
  obtain ⟨B, hB⟩ := hb
  apply right_derivative_integral (μ.restrict (trajectory ⁻¹' A)) (hp s) hP
    (V := fun z => v (OrbitSurface.projection Γ z)) (G := fun z => G (OrbitSurface.projection Γ z))
    h0 ⟨B, fun _ => hB _⟩ hd hC
  intro h
  rw [show ((s : ℝ) + (h : ℝ)).toNNReal = s + h by rw [← NNReal.coe_add, Real.toNNReal_coe],
    setIntegral_map (μ := μ) (f := fun w : Ω => v (w (s + h))) ha
      (hv.comp (continuous_eval_const (s + h))).aestronglyMeasurable htr.aemeasurable]
  exact hMarkov h

end BrownianEstimates
end WP.V5.Local.ConformalWitness.AnchoredHull

end

/-! Projecting an infinite-lifetime point process with the one-step
hyperbolic generator to a native Brownian law on the old quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology ContDiff Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ]

local notation "Q" => OrbitSurface Γ
local notation "Ω" => NativeBrownianPath Γ

local instance : MeasurableSpace Ω := borel Ω
local instance : BorelSpace Ω := ⟨rfl⟩

namespace BrownianEstimates

/-- The point process is started from an arbitrary point upstairs and
the test is always evaluated after projection. -/
def transition {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (pointFrom : ℍ → X → ℝ≥0 → ℍ) (v : Q → ℝ) (h : ℝ≥0) (z : ℍ) : ℝ :=
  ∫ p, v (OrbitSurface.projection Γ (pointFrom z p h)) ∂μ

omit [DiscreteTopology Γ] in
theorem transition_measurable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {pointFrom : ℍ → X → ℝ≥0 → ℍ}
    (hp : ∀ t, Measurable fun p : ℍ × X => pointFrom p.1 p.2 t)
    {v : Q → ℝ} (hv : Continuous v) (h : ℝ≥0) :
    Measurable (transition μ pointFrom v h) := by
  have hm := (hv.comp (OrbitSurface.continuous_projection Γ)).measurable.comp (hp h)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

omit [DiscreteTopology Γ] in
theorem transition_zero {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {pointFrom : ℍ → X → ℝ≥0 → ℍ}
    (h0 : ∀ z, ∀ᵐ p ∂μ, pointFrom z p 0 = z)
    (v : Q → ℝ) (z : ℍ) :
    transition μ pointFrom v 0 z = v (OrbitSurface.projection Γ z) := by
  unfold transition
  have he : (fun p => v (OrbitSurface.projection Γ (pointFrom z p 0))) =ᵐ[μ]
      fun _ => v (OrbitSurface.projection Γ z) :=
    (h0 z).mono fun _ h => congrArg (v ∘ OrbitSurface.projection Γ) h
  rw [integral_congr_ae he, integral_const, probReal_univ, one_smul]

end BrownianEstimates

open BrownianEstimates

/-- The initial point in each fiber is chosen by the canonical
representative. The measurable path map has infinite lifetime. -/
def NativeBrownianLaw.of_pointProcess (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (pointFrom : ℍ → X → ℝ≥0 → ℍ)
    (trajectory : ℍ → X → NativeBrownianPath Γ)
    (hp : ∀ t, Measurable fun p : ℍ × X => pointFrom p.1 p.2 t)
    (htr : ∀ z, Measurable (trajectory z))
    (hπ : ∀ z p t, OrbitSurface.projection Γ (pointFrom z p t) = trajectory z p t)
    (h0 : ∀ z, ∀ᵐ p ∂μ, pointFrom z p 0 = z)
    (hMarkov : ∀ v : OrbitSurface Γ → ℝ, Continuous v → HasCompactSupport v →
      ∀ z : ℍ, ∀ s : ℝ≥0, ∀ A : Set (NativeBrownianPath Γ),
      MeasurableSet[nativeBrownianFiltration Γ s] A → ∀ h : ℝ≥0,
        (∫ p in trajectory z ⁻¹' A, v (trajectory z p (s + h)) ∂μ) =
          ∫ p in trajectory z ⁻¹' A, transition μ pointFrom v h (pointFrom z p s) ∂μ)
    (hd : ∀ v : OrbitSurface Γ → ℝ,
      ∀ hv : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ v) (z : ℂ),
      HasCompactSupport v → ∀ z : ℍ,
      HasDerivWithinAt (fun h : ℝ => transition μ pointFrom v h.toNNReal z)
        (nativeBrownianGenerator Γ v hv (OrbitSurface.projection Γ z)) (Ici 0) 0)
    (hC : ∀ v : OrbitSurface Γ → ℝ,
      (∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ v) (z : ℂ)) →
      HasCompactSupport v → ∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ z : ℍ,
        ‖transition μ pointFrom v h.toNNReal z - v (OrbitSurface.projection Γ z)‖ ≤ h * C) :
    NativeBrownianLaw Γ := by
  let paths := fun o => μ.map (trajectory (OrbitSurface.representative Γ o))
  refine NativeBrownianLaw.of_rightDerivative Γ paths ?_ ?_ ?_
  · intro o
    exact (Measure.isProbabilityMeasure_map_iff (htr _).aemeasurable).mpr inferInstance
  · intro o
    let z := OrbitSurface.representative Γ o
    have hm : MeasurableSet {w : NativeBrownianPath Γ | w 0 = o} :=
      (continuous_eval_const (0 : ℝ≥0)).measurable (measurableSet_singleton o)
    apply (ae_map_iff (htr z).aemeasurable hm).mpr
    filter_upwards [h0 z] with p hp'
    rw [← hπ, hp']
    exact OrbitSurface.representative_rightInverse Γ o
  · intro v hv hs o s A hA
    let z := OrbitSurface.representative Γ o
    have hc : Continuous v := by
      apply (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.continuous_iff.mpr
      have he : v ∘ OrbitSurface.projection Γ =
          realComplexLift Γ v ∘ UpperHalfPlane.coe := by
        funext w
        exact (realComplexLift_projection Γ v w).symm
      rw [he]
      exact continuous_iff_continuousAt.mpr fun w =>
        (hv w).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
    have hp' (t : ℝ≥0) : Measurable (fun p => pointFrom z p t) :=
      (hp t).comp (measurable_const.prodMk measurable_id)
    exact rightDerivative_of_markov μ (htr z) (point := pointFrom z) hp' (hπ z)
      hc (nativeBrownianGenerator_continuous Γ v hv) (hs.exists_bound_of_continuous hc)
      (transition_measurable μ hp hc) (transition_zero μ h0 v) (hd v hv hs)
      (hC v hv hs) hA (hMarkov v hc hs z s A hA)

end WP.V5.Local.ConformalWitness.AnchoredHull
