import Papers.WP.Proof.Local.ConformalWitness.NativeBrownianCriterion
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Pathwise realization of the hyperbolic diffusion in upper half-plane
coordinates. The second coordinate determines the clock of the first. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.AnchoredHull.WienerClock
open WP.Geometry.HyperbolicModel

abbrev PathR := C(ℝ≥0, ℝ)

def altitude (z : ℍ) (b : PathR) (t : ℝ≥0) : ℝ :=
  z.im * Real.exp (b t - b 0 - (t : ℝ)/2)

theorem altitude_pos (z : ℍ) (b : PathR) (t : ℝ≥0) : 0 < altitude z b t :=
  mul_pos z.im_pos (Real.exp_pos _)

theorem continuous_altitude (z : ℍ) :
    Continuous (fun p : PathR × ℝ≥0 => altitude z p.1 p.2) := by
  unfold altitude
  fun_prop

def clock (z : ℍ) (b : PathR) (t : ℝ≥0) : ℝ≥0 :=
  (∫ r in (0 : ℝ)..(t : ℝ), altitude z b r.toNNReal ^ 2).toNNReal

theorem clock_coe (z : ℍ) (b : PathR) (t : ℝ≥0) :
    (clock z b t : ℝ) = ∫ r in (0 : ℝ)..(t : ℝ), altitude z b r.toNNReal ^ 2 :=
  Real.coe_toNNReal _ (intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ => sq_nonneg _)

theorem continuous_clock (z : ℍ) : Continuous (fun p : PathR × ℝ≥0 => clock z p.1 p.2) := by
  refine (show Continuous Real.toNNReal by fun_prop).comp ?_
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
  · exact ((continuous_altitude z).comp (continuous_fst.fst.prodMk
      ((show Continuous Real.toNNReal by fun_prop).comp continuous_snd))).pow 2
  · fun_prop

theorem clock_mono (z : ℍ) (b : PathR) : Monotone (clock z b) := by
  intro s t h
  change (clock z b s : ℝ) ≤ (clock z b t : ℝ)
  rw [clock_coe,clock_coe]
  have hc : Continuous (fun r : ℝ => altitude z b r.toNNReal ^ 2) :=
    ((continuous_altitude z).comp (continuous_const.prodMk
      (show Continuous Real.toNNReal by fun_prop))).pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s)
    (hc.intervalIntegrable s t)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg h fun _ _ => sq_nonneg _)

theorem clock_derivative (z : ℍ) (b : PathR) (t : ℝ≥0) :
    HasDerivWithinAt (fun r : ℝ => (clock z b r.toNNReal : ℝ)) (altitude z b t ^ 2)
      (Ici (t : ℝ)) t := by
  let f := fun r : ℝ => altitude z b r.toNNReal ^ 2
  have hc : Continuous f :=
    ((continuous_altitude z).comp (continuous_const.prodMk
      (show Continuous Real.toNNReal by fun_prop))).pow 2
  have hh := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have ht : f t = altitude z b t ^ 2 := by simp [f]
  rw [ht] at hh
  refine hh.hasDerivWithinAt.congr (fun r hr => ?_) ?_
  · rw [clock_coe, Real.coe_toNNReal _ (t.coe_nonneg.trans hr)]
  · simp only [clock_coe, Real.coe_toNNReal _ t.coe_nonneg, f]

def point (z : ℍ) (p : PathR × PathR) (t : ℝ≥0) : ℍ :=
  ⟨⟨z.re + (p.2 (clock z p.1 t) - p.2 0), altitude z p.1 t⟩, altitude_pos z p.1 t⟩

theorem point_zero (z : ℍ) (p : PathR × PathR) : point z p 0 = z := by
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp [point, clock, altitude]

theorem continuous_point (z : ℍ) :
    Continuous (fun x : (PathR × PathR) × ℝ≥0 => point z x.1 x.2) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  let f := fun x : (PathR × PathR) × ℝ≥0 => (x.1.1,x.2)
  have hf : Continuous f := continuous_fst.fst.prodMk continuous_snd
  have hx : Continuous (fun x : (PathR × PathR) × ℝ≥0 =>
      z.re + (x.1.2 (clock z x.1.1 x.2) - x.1.2 0)) :=
    continuous_const.add ((continuous_fst.snd.eval ((continuous_clock z).comp hf)).sub
      (continuous_fst.snd.eval continuous_const))
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (hx.prodMk ((continuous_altitude z).comp hf))

variable (Γ : Subgroup SL(2, ℝ))

def trajectory (z : ℍ) (p : PathR × PathR) : NativeBrownianPath Γ :=
  ⟨fun t => OrbitSurface.projection Γ (point z p t),
    (OrbitSurface.continuous_projection Γ).comp
      ((continuous_point z).comp (continuous_const.prodMk continuous_id))⟩

theorem continuous_trajectory (z : ℍ) : Continuous (trajectory Γ z) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <|
    (OrbitSurface.continuous_projection Γ).comp (continuous_point z)

theorem trajectory_zero (z : ℍ) (p : PathR × PathR) :
    trajectory Γ z p 0 = OrbitSurface.projection Γ z :=
  congrArg (OrbitSurface.projection Γ) (point_zero z p)

end WP.V5.Local.ConformalWitness.AnchoredHull.WienerClock
end


/-! Split a continuous Wiener path into its stopped past and an
independent continuous future with the original path distribution. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull.WienerClock

local notation "Ω₀" => C(ℝ≥0, ℝ)

def future (s : ℝ≥0) (b : Ω₀) : Ω₀ :=
  ⟨fun h => b (s+h) - b s, (b.continuous.comp (continuous_const.add continuous_id)).sub
    continuous_const⟩

def past (s : ℝ≥0) (b : Ω₀) : Ω₀ :=
  ⟨fun h => b (min h s), b.continuous.comp (continuous_id.min continuous_const)⟩

theorem continuous_future : Continuous (fun x : ℝ≥0 × Ω₀ => future x.1 x.2) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <|
    (continuous_fst.snd.eval (continuous_fst.fst.add continuous_snd)).sub
      (continuous_fst.snd.eval continuous_fst.fst)

theorem continuous_past : Continuous (fun x : ℝ≥0 × Ω₀ => past x.1 x.2) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <|
    continuous_fst.snd.eval (continuous_snd.min continuous_fst.fst)

variable {μ : Measure Ω₀}

private theorem path_comap_le {X : Type*} [mX : MeasurableSpace X] (f : Ω₀ → Ω₀) (g : Ω₀ → X)
    (hg : ∀ t, ∃ k : X → ℝ, Measurable k ∧ (fun b => f b t) = k ∘ g) :
    MeasurableSpace.comap f ContinuousMap.measurableSpace ≤ MeasurableSpace.comap g mX := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  apply iSup_le
  intro t
  rw [MeasurableSpace.comap_comp]
  obtain ⟨k,hk,he⟩ := hg t
  exact MeasurableSpace.comap_le_comap_of_eq_comp k hk he

theorem indep_future_past (h : IsBrownianReal (fun t (b : Ω₀) => b t) μ) (s : ℝ≥0) :
    IndepFun (future s) (past s) μ := by
  have hi := h.toIsPreBrownianReal.indepFun_shift s
  refine indep_of_indep_of_le hi (path_comap_le (future s) _ ?_) (path_comap_le (past s) _ ?_)
  · exact fun t => ⟨_, measurable_pi_apply t, rfl⟩
  · exact fun t => ⟨_, measurable_pi_apply (⟨min t s, min_le_right t s⟩ : Iic s), rfl⟩

private theorem path_law (h : IsBrownianReal (fun t (b : Ω₀) => b t) μ)
    (f : Ω₀ → Ω₀) (hf : Measurable f)
    (h' : IsBrownianReal (fun t b => f b t) μ) : μ.map f = μ := by
  let ι : Ω₀ → (ℝ≥0 → ℝ) := fun b => b
  have hm : Measurable ι := measurable_pi_iff.mpr (fun _ => ContinuousMap.measurable_eval _)
  have hl : IsProjectiveLimit ((μ.map f).map ι) BrownianReal.projectiveFamily := by
    intro I
    rw [Measure.map_map hm hf, Measure.map_map I.measurable_restrict (hm.comp hf)]
    exact (h'.toIsPreBrownianReal.hasLaw I).map_eq
  have hr : IsProjectiveLimit (μ.map ι) BrownianReal.projectiveFamily := by
    intro I
    rw [Measure.map_map I.measurable_restrict hm]
    exact (h.toIsPreBrownianReal.hasLaw I).map_eq
  have he := hl.unique hr
  have heval : Measurable[(MeasurableSpace.pi.comap ι)] (id : Ω₀ → Ω₀) := by
    exact Measurable.of_comap_le (path_comap_le id ι fun t => ⟨_, measurable_pi_apply t, rfl⟩)
  ext S hS
  obtain ⟨T,hT,hTS⟩ := heval hS
  change ι ⁻¹' T = S at hTS
  rw [← hTS, ← Measure.map_apply hm hT, he, Measure.map_apply hm hT]

theorem map_future_eq (h : IsBrownianReal (fun t (b : Ω₀) => b t) μ) (s : ℝ≥0) :
    μ.map (future s) = μ :=
  path_law h _ (continuous_future.comp (continuous_const.prodMk continuous_id)).measurable
    (h.shift s)

end WP.V5.Local.ConformalWitness.AnchoredHull.WienerClock
end


/-! Deterministic restart of the time-changed projected paths. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.AnchoredHull.WienerClock
open WP.Geometry.HyperbolicModel

theorem clock_scale (z : ℍ) (b : PathR) (t : ℝ≥0) :
    (clock z b t : ℝ) = z.im ^ 2 * (clock UpperHalfPlane.I b t : ℝ) := by
  rw [clock_coe,clock_coe,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  simp [altitude, mul_pow]

set_option maxHeartbeats 900000 in
-- Joint continuity uses both path evaluations and the variable integration clock.
theorem point_joint_continuous (t : ℝ≥0) :
    Continuous (fun p : ℍ × (PathR × PathR) => point p.1 p.2 t) := by
  have ht : Continuous (fun p : ℍ × (PathR × PathR) => clock p.1 p.2.1 t) := by
    apply NNReal.isEmbedding_coe.continuous_iff.mpr
    simp only [Function.comp_def]
    rw [show (fun p : ℍ × (PathR × PathR) => (clock p.1 p.2.1 t : ℝ)) =
      (fun p => p.1.im ^ 2 * (clock UpperHalfPlane.I p.2.1 t : ℝ)) from
      funext fun _ => clock_scale _ _ _]
    have hprod : Continuous (fun p : ℍ × (PathR × PathR) => (p.2.1,t)) :=
      continuous_snd.fst.prodMk continuous_const
    exact ((UpperHalfPlane.continuous_im.comp continuous_fst).pow 2).mul
      (NNReal.continuous_coe.comp ((continuous_clock UpperHalfPlane.I).comp hprod))
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  have hx : Continuous (fun p : ℍ × (PathR × PathR) =>
      p.1.re + (p.2.2 (clock p.1 p.2.1 t) - p.2.2 0)) :=
    (UpperHalfPlane.continuous_re.comp continuous_fst).add
      ((continuous_snd.snd.eval ht).sub (continuous_snd.snd.eval continuous_const))
  have hy : Continuous (fun p : ℍ × (PathR × PathR) => altitude p.1 p.2.1 t) := by
    unfold altitude
    fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp (hx.prodMk hy)

theorem altitude_restart (z : ℍ) (p : PathR × PathR) (s h : ℝ≥0) :
    altitude z p.1 (s+h) = altitude (point z p s) (future s p.1) h := by
  have hy : (point z p s).im = altitude z p.1 s := rfl
  simp only [altitude, hy, future, ContinuousMap.coe_mk, add_zero, sub_self, sub_zero,
    NNReal.coe_add, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem clock_restart (z : ℍ) (p : PathR × PathR) (s h : ℝ≥0) :
    clock z p.1 (s+h) = clock z p.1 s + clock (point z p s) (future s p.1) h := by
  let f : ℝ → ℝ := fun r => altitude z p.1 r.toNNReal ^ 2
  have hc : Continuous f := ((continuous_altitude z).comp (continuous_const.prodMk
    (show Continuous Real.toNNReal by fun_prop))).pow 2
  apply NNReal.eq
  rw [NNReal.coe_add,clock_coe,clock_coe,clock_coe,NNReal.coe_add]
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 s)
    (hc.intervalIntegrable s ((s : ℝ) + h))
  refine hi.symm.trans (congrArg ((∫ x in (0 : ℝ)..(s : ℝ), f x) + ·) ?_)
  have he := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := h) f (s : ℝ)
  rw [add_zero] at he
  rw [← he]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le h.coe_nonneg] at hr
  have hx : ((s : ℝ) + r).toNNReal = s + r.toNNReal := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (add_nonneg s.coe_nonneg hr.1), NNReal.coe_add,
      Real.coe_toNNReal _ hr.1]
  dsimp only [f]
  rw [hx, altitude_restart]

theorem point_restart (z : ℍ) (p : PathR × PathR) (s h : ℝ≥0) :
    point z p (s+h) = point (point z p s) (future s p.1, future (clock z p.1 s) p.2) h := by
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change z.re + (p.2 (clock z p.1 (s+h)) - p.2 0) =
      (z.re + (p.2 (clock z p.1 s) - p.2 0)) + _
    rw [clock_restart]
    simp only [future, ContinuousMap.coe_mk, add_zero]
    ring
  · exact altitude_restart z p s h

end WP.V5.Local.ConformalWitness.AnchoredHull.WienerClock
end


/-! Independent restart at a deterministic physical time. The horizontal
clock is random and depends only on the vertical past. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.AnchoredHull.WienerClock
open WP.Geometry.HyperbolicModel

abbrev Sample := PathR × PathR

theorem past_clock (z : ℍ) (s : ℝ≥0) (b : PathR) {r : ℝ≥0} (hr : r ≤ s) :
    clock z (past s b) r = clock z b r := by
  apply NNReal.eq
  rw [clock_coe,clock_coe]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le r.coe_nonneg] at hx
  have he : x.toNNReal ≤ s := by
    change (x.toNNReal : ℝ) ≤ s
    rw [Real.coe_toNNReal _ hx.1]
    exact hx.2.trans hr
  simp [altitude, past, min_eq_left he]

def stopped (z : ℍ) (s : ℝ≥0) (p : Sample) : Sample :=
  (past s p.1, past (clock z p.1 s) p.2)

def restarted (z : ℍ) (s : ℝ≥0) (p : Sample) : Sample :=
  (future s p.1, future (clock z p.1 s) p.2)

theorem stopped_eq (z : ℍ) (s : ℝ≥0) (p : Sample) {r : ℝ≥0} (hr : r ≤ s) :
    point z (stopped z s p) r = point z p r := by
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change z.re + ((past (clock z p.1 s) p.2) (clock z (past s p.1) r) - _) =
      z.re + (p.2 (clock z p.1 r) - p.2 0)
    rw [past_clock _ _ _ hr]
    simp [stopped, past, min_eq_left (clock_mono z p.1 hr)]
  · change altitude z (past s p.1) r = altitude z p.1 r
    simp [altitude, past, min_eq_left hr]

theorem continuous_stopped (z : ℍ) (s : ℝ≥0) : Continuous (stopped z s) :=
  (continuous_past.comp (continuous_const.prodMk continuous_fst)).prodMk
    (continuous_past.comp (((continuous_clock z).comp (continuous_fst.prodMk
      continuous_const)).prodMk continuous_snd))

theorem continuous_restarted (z : ℍ) (s : ℝ≥0) : Continuous (restarted z s) :=
  (continuous_future.comp (continuous_const.prodMk continuous_fst)).prodMk
    (continuous_future.comp (((continuous_clock z).comp (continuous_fst.prodMk
      continuous_const)).prodMk continuous_snd))

variable {μ : Measure PathR} [IsProbabilityMeasure μ]

theorem split_one (h : IsBrownianReal (fun t (b : PathR) => b t) μ) (s : ℝ≥0)
    (F : Sample → ℝ≥0∞) (hm : Measurable F) :
    (∫⁻ b, F (past s b, future s b) ∂μ) = ∫⁻ b, ∫⁻ c, F (past s b,c) ∂μ ∂μ := by
  have hp : Measurable (past s) :=
    (continuous_past.comp (continuous_const.prodMk continuous_id)).measurable
  have hf : Measurable (future s) :=
    (continuous_future.comp (continuous_const.prodMk continuous_id)).measurable
  have he := IndepFun.map_prod_eq_prod_map_map hp.aemeasurable hf.aemeasurable
    (indep_future_past h s).symm
  rw [← lintegral_map hm (hp.prodMk hf), he, map_future_eq h, lintegral_prod _ hm.aemeasurable]
  exact lintegral_map hm.lintegral_prod_right' hp

theorem split_two (h : IsBrownianReal (fun t (b : PathR) => b t) μ) (z : ℍ) (s : ℝ≥0)
    (F : Sample × Sample → ℝ≥0∞) (hm : Measurable F) :
    (∫⁻ p, F (stopped z s p, restarted z s p) ∂μ.prod μ) =
    ∫⁻ p, ∫⁻ q, F (stopped z s p, q) ∂μ.prod μ ∂μ.prod μ := by
  let K : Sample → PathR → PathR → ℝ≥0∞ := fun q w u =>
    F ((q.1, past (clock z q.1 s) w), (q.2,u))
  have hK : Measurable (fun p : (Sample × PathR) × PathR => K p.1.1 p.1.2 p.2) :=
    hm.comp ((measurable_fst.fst.fst.prodMk (continuous_past.measurable.comp
      (((continuous_clock z).measurable.comp (measurable_fst.fst.fst.prodMk
        measurable_const)).prodMk measurable_fst.snd))).prodMk
          (measurable_fst.fst.snd.prodMk measurable_snd))
  have h1 (b : PathR) :
      (∫⁻ w, F (stopped z s (b,w), restarted z s (b,w)) ∂μ) =
        ∫⁻ w, ∫⁻ u, K (past s b, future s b) w u ∂μ ∂μ := by
    have hh := split_one h (clock z b s) (fun x => F ((past s b,x.1),(future s b,x.2)))
      (hm.comp ((measurable_const.prodMk measurable_fst).prodMk
        (measurable_const.prodMk measurable_snd)))
    dsimp only [K]
    rw [past_clock z s b le_rfl]
    exact hh
  have hJ : Measurable (fun p : Sample × PathR => ∫⁻ u, K p.1 p.2 u ∂μ) :=
    hK.lintegral_prod_right'
  have h2 (b : PathR) :
      (∫⁻ c, ∫⁻ w, ∫⁻ u, K (past s b,c) w u ∂μ ∂μ ∂μ) =
        ∫⁻ w, ∫⁻ q, F (stopped z s (b,w),q) ∂μ.prod μ ∂μ := by
    rw [lintegral_lintegral_swap]
    · apply lintegral_congr
      intro w
      dsimp only [K]
      rw [past_clock z s b le_rfl]
      exact (lintegral_prod (fun q => F (stopped z s (b,w),q))
        (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
    · exact (hJ.comp ((measurable_const.prodMk measurable_fst).prodMk
        measurable_snd)).aemeasurable
  rw [lintegral_prod (fun p => F (stopped z s p, restarted z s p))
    (hm.comp ((continuous_stopped z s).measurable.prodMk
    (continuous_restarted z s).measurable)).aemeasurable,
    lintegral_prod (fun p => ∫⁻ q, F (stopped z s p,q) ∂μ.prod μ)
      (hm.lintegral_prod_right'.comp (continuous_stopped z s).measurable).aemeasurable]
  exact (lintegral_congr h1).trans ((split_one h s
    (fun p => ∫⁻ w, ∫⁻ u, K p w u ∂μ ∂μ) hJ.lintegral_prod_right').trans (lintegral_congr h2))

end WP.V5.Local.ConformalWitness.AnchoredHull.WienerClock
end


/-! Conditional expectations on the projected trajectory, without a
choice of lift of the path after the initial time. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.ConformalWitness.AnchoredHull.WienerClock
open WP.Geometry.HyperbolicModel

variable {μ : Measure PathR} [IsProbabilityMeasure μ]

theorem split_law (h : IsBrownianReal (fun t (b : PathR) => b t) μ) (z : ℍ) (s : ℝ≥0) :
    (μ.prod μ).map (fun p => (stopped z s p, restarted z s p)) =
      ((μ.prod μ).prod (μ.prod μ)).map (fun p => (stopped z s p.1,p.2)) := by
  have hm := (continuous_stopped z s).measurable
  have hn := (continuous_restarted z s).measurable
  have hM : Measurable (fun p : Sample × Sample => (stopped z s p.1,p.2)) :=
    (hm.comp measurable_fst).prodMk measurable_snd
  ext T hT
  let F : Sample × Sample → ℝ≥0∞ := T.indicator 1
  have hf : Measurable F := measurable_one.indicator hT
  rw [← lintegral_indicator_one hT, ← lintegral_indicator_one hT,
    lintegral_map hf (hm.prodMk hn), lintegral_map hf hM]
  exact (split_two h z s F hf).trans (lintegral_prod
    (fun p : Sample × Sample => F (stopped z s p.1,p.2)) (hf.comp hM).aemeasurable).symm

theorem split_integral (h : IsBrownianReal (fun t (b : PathR) => b t) μ) (z : ℍ) (s : ℝ≥0)
    (F : Sample × Sample → ℝ) (hF : Measurable F) (C : ℝ) (hC : ∀ p, ‖F p‖ ≤ C) :
    (∫ p, F (stopped z s p, restarted z s p) ∂μ.prod μ) =
      ∫ p, ∫ q, F (stopped z s p,q) ∂μ.prod μ ∂μ.prod μ := by
  have hm := (continuous_stopped z s).measurable
  have hn := (continuous_restarted z s).measurable
  have hM : Measurable (fun p : Sample × Sample => (stopped z s p.1,p.2)) :=
    (hm.comp measurable_fst).prodMk measurable_snd
  have hi : Integrable (fun p : Sample × Sample => F (stopped z s p.1,p.2))
      ((μ.prod μ).prod (μ.prod μ)) :=
    (integrable_const C).mono' (hF.comp hM).aestronglyMeasurable
      (Eventually.of_forall fun _ => hC _)
  exact (integral_map (hm.prodMk hn).aemeasurable hF.aestronglyMeasurable).symm.trans
    ((congrArg (fun ν => ∫ p, F p ∂ν) (split_law h z s)).trans
      ((integral_map hM.aemeasurable hF.aestronglyMeasurable).trans (integral_prod _ hi)))

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
local notation "Ω" => NativeBrownianPath Γ
local instance : MeasurableSpace Ω := borel Ω
local instance : BorelSpace Ω := ⟨rfl⟩

theorem history_eq (z : ℍ) (s : ℝ≥0) (A : Set Ω)
    (hA : MeasurableSet[nativeBrownianFiltration Γ s] A) (p : Sample) :
    trajectory Γ z (stopped z s p) ∈ A ↔ trajectory Γ z p ∈ A := by
  rw [nativeBrownianFiltration, Filtration.natural_eq_comap] at hA
  obtain ⟨U,_,rfl⟩ := hA
  simp only [mem_preimage]
  have he : (fun t : Iic s => trajectory Γ z (stopped z s p) t.val) =
      (fun t : Iic s => trajectory Γ z p t.val) :=
    funext fun t => congrArg (OrbitSurface.projection Γ) (stopped_eq z s p t.property)
  rw [he]

theorem point_markov (hb : IsBrownianReal (fun t (b : PathR) => b t) μ)
    (v : OrbitSurface Γ → ℝ) (hv : Continuous v) (hs : HasCompactSupport v)
    (z : ℍ) (s : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[nativeBrownianFiltration Γ s] A)
    (t : ℝ≥0) :
    (∫ p in trajectory Γ z ⁻¹' A, v (trajectory Γ z p (s+t)) ∂μ.prod μ) =
      ∫ p in trajectory Γ z ⁻¹' A,
        ∫ q, v (OrbitSurface.projection Γ (point (point z p s) q t)) ∂μ.prod μ ∂μ.prod μ := by
  let H := trajectory Γ z ⁻¹' A
  let f := fun q : Sample × Sample =>
    v (OrbitSurface.projection Γ (point (point z q.1 s) q.2 t))
  let F := (Prod.fst ⁻¹' H).indicator f
  have hH : MeasurableSet H :=
    (continuous_trajectory Γ z).measurable ((nativeBrownianFiltration Γ).le s A hA)
  have hF : Measurable F := by
    have h1 : Continuous (fun p : Sample => point z p s) :=
      (continuous_point z).comp (continuous_id.prodMk continuous_const)
    have hc : Continuous f := hv.comp ((OrbitSurface.continuous_projection Γ).comp
      ((point_joint_continuous t).comp ((h1.comp continuous_fst).prodMk continuous_snd)))
    exact hc.measurable.indicator (measurable_fst hH)
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hv
  have hB : ∀ q, ‖F q‖ ≤ C := by
    intro q
    exact (norm_indicator_le_norm_self f q).trans (hC _)
  have hmem (p q : Sample) : (stopped z s p,q) ∈ Prod.fst ⁻¹' H ↔ p ∈ H :=
    history_eq Γ z s A hA p
  rw [← integral_indicator hH, ← integral_indicator hH]
  refine Eq.trans ?_ ((split_integral hb z s F hF C hB).trans ?_)
  · apply integral_congr_ae
    filter_upwards with p
    by_cases hp : p ∈ H
    · rw [indicator_of_mem hp, show F _ = _ from
        indicator_of_mem ((hmem p (restarted z s p)).mpr hp) f]
      change v (OrbitSurface.projection Γ (point z p (s+t))) =
        v (OrbitSurface.projection Γ (point (point z (stopped z s p) s) (restarted z s p) t))
      rw [stopped_eq _ _ _ le_rfl, point_restart]
      rfl
    · exact (indicator_of_notMem hp _).trans
        (indicator_of_notMem (mt (hmem p _).mp hp) f).symm
  · apply integral_congr_ae
    filter_upwards with p
    by_cases hp : p ∈ H
    · rw [indicator_of_mem hp]
      apply integral_congr_ae
      filter_upwards with q
      exact (indicator_of_mem ((hmem p q).mpr hp) f).trans
        (congrArg (fun a => v (OrbitSurface.projection Γ (point a q t)))
          (stopped_eq z s p le_rfl))
    · rw [indicator_of_notMem hp]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun q =>
        indicator_of_notMem (mt (hmem p q).mp hp) f)

end WP.V5.Local.ConformalWitness.AnchoredHull.WienerClock
end
