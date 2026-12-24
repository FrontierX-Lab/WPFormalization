import Papers.WP.Proof.Local.WienerPathMarkov
import Papers.WP.Proof.Local.BrownianPointMoments
import Papers.WP.Proof.Probability.StandardWiener

/-! Moments of the vertical displacement from the same vertical driver. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.ConformalWitness.AnchoredHull.WienerClock
open WP.Geometry.HyperbolicModel
variable {μ : Measure PathR}

theorem altitude_power (hb : IsBrownianReal (fun t (b : PathR) => b t) μ)
    (z : ℍ) (t : ℝ≥0) (n : ℕ) :
    Integrable (fun b => altitude z b t ^ n) μ ∧
    (∫ b, altitude z b t ^ n ∂μ) =
      z.im ^ n * Real.exp (((n : ℝ) ^ 2 - n) * (t : ℝ) / 2) := by
  have he := hb.toIsPreBrownianReal.hasLaw_eval t
  let K := z.im ^ n * Real.exp (-(n : ℝ) * (t : ℝ) / 2)
  have ha : (fun b => altitude z b t ^ n) =ᵐ[μ]
      (fun b : PathR => K * Real.exp ((n : ℝ) * b t)) := by
    filter_upwards [hb.toIsPreBrownianReal.eval_zero_ae_eq_zero] with b hb0
    change b 0 = 0 at hb0
    dsimp only [K, altitude]
    rw [hb0, mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  refine ⟨((he.integrable_comp (integrable_exp_mul_gaussianReal (n : ℝ))).const_mul
    K).congr ha.symm, ?_⟩
  rw [integral_congr_ae ha, integral_const_mul]
  change K * mgf (fun b : PathR => b t) μ n = _
  rw [mgf_gaussianReal he]
  dsimp only [K]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring


theorem altitude_mean (hb : IsBrownianReal (fun t (b : PathR) => b t) μ)
    (z : ℍ) (t : ℝ≥0) :
    Integrable (fun b => altitude z b t) μ ∧ (∫ b, altitude z b t ∂μ) = z.im := by
  simpa using altitude_power hb z t 1

variable [IsProbabilityMeasure μ]

theorem vertical_mean (hb : IsBrownianReal (fun t (b : PathR) => b t) μ)
    (z : ℍ) (t : ℝ≥0) :
    Integrable (fun b => altitude z b t - z.im) μ ∧
      (∫ b, altitude z b t - z.im ∂μ) = 0 := by
  obtain ⟨hi, he⟩ := altitude_mean hb z t
  refine ⟨hi.sub (integrable_const _), ?_⟩
  rw [integral_sub hi (integrable_const _), he, integral_const, probReal_univ, one_smul, sub_self]

theorem vertical_second (hb : IsBrownianReal (fun t (b : PathR) => b t) μ)
    (z : ℍ) (t : ℝ≥0) :
    Integrable (fun b => (altitude z b t - z.im) ^ 2) μ ∧
      (∫ b, (altitude z b t - z.im) ^ 2 ∂μ) = z.im ^ 2 * (Real.exp t - 1) := by
  obtain ⟨hi, he⟩ := altitude_mean hb z t
  obtain ⟨hi2, he2⟩ := altitude_power hb z t 2
  have eq : (fun b => (altitude z b t - z.im) ^ 2) =
      fun b => altitude z b t ^ 2 - 2 * z.im * altitude z b t + z.im ^ 2 := by
    ext
    ring
  rw [eq]
  have h1 := hi2.sub (hi.const_mul (2 * z.im))
  simp only [Pi.sub_def] at h1
  refine ⟨h1.add (integrable_const _), ?_⟩
  rw [integral_add h1 (integrable_const _), integral_sub hi2 (hi.const_mul _),
    integral_const_mul, he, he2, integral_const, probReal_univ, one_smul]
  norm_num
  ring_nf

theorem vertical_fourth (hb : IsBrownianReal (fun t (b : PathR) => b t) μ)
    (z : ℍ) (t : ℝ≥0) :
    Integrable (fun b => (altitude z b t - z.im) ^ 4) μ ∧
      (∫ b, (altitude z b t - z.im) ^ 4 ∂μ) =
        z.im ^ 4 * (Real.exp (6 * t) - 4 * Real.exp (3 * t) + 6 * Real.exp t - 3) := by
  obtain ⟨hi, he⟩ := altitude_mean hb z t
  obtain ⟨h2, e2⟩ := altitude_power hb z t 2
  obtain ⟨h3, e3⟩ := altitude_power hb z t 3
  obtain ⟨h4, e4⟩ := altitude_power hb z t 4
  have eq : (fun b => (altitude z b t - z.im) ^ 4) =
      fun b => altitude z b t ^ 4 - 4 * z.im * altitude z b t ^ 3 +
        6 * z.im ^ 2 * altitude z b t ^ 2 - 4 * z.im ^ 3 * altitude z b t + z.im ^ 4 := by
    ext
    ring
  rw [eq]
  have i3 := h4.sub (h3.const_mul (4 * z.im))
  have i2 := i3.add (h2.const_mul (6 * z.im ^ 2))
  have i1 := i2.sub (hi.const_mul (4 * z.im ^ 3))
  simp only [Pi.sub_def, Pi.add_def] at i1 i2 i3
  refine ⟨i1.add (integrable_const _), ?_⟩
  rw [integral_add i1 (integrable_const _), integral_sub i2 (hi.const_mul _),
    integral_add i3 (h2.const_mul _), integral_sub h4 (h3.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    he, e2, e3, e4, integral_const, probReal_univ, one_smul]
  norm_num
  ring_nf

theorem vertical_fourth_derivative (hb : IsBrownianReal (fun t (b : PathR) => b t) μ)
    (z : ℍ) :
    HasDerivWithinAt (fun r : ℝ => ∫ b, (altitude z b r.toNNReal - z.im) ^ 4 ∂μ)
      0 (Ici 0) 0 := by
  have h := (((((hasDerivAt_id' (0 : ℝ)).const_mul 6).exp.sub
    (((hasDerivAt_id' (0 : ℝ)).const_mul 3).exp.const_mul 4)).add
      ((Real.hasDerivAt_exp 0).const_mul 6)).sub_const 3).const_mul (z.im ^ 4)
  norm_num at h
  refine h.hasDerivWithinAt.congr (fun x hx => ?_) ?_
  · rw [(vertical_fourth hb z x.toNNReal).2, Real.coe_toNNReal _ hx]
  · simp [(vertical_fourth hb z 0).2]

end WP.V5.Local.ConformalWitness.AnchoredHull.WienerClock
end

/-! Fubini for the vertical clock and a second moment estimate. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.ConformalWitness.AnchoredHull.WienerClock
open WP.Geometry.HyperbolicModel
variable {μ : Measure PathR} [IsProbabilityMeasure μ]

theorem power_time_integral (hb : IsBrownianReal (fun t (b : PathR) => b t) μ)
    (z : ℍ) (t : ℝ≥0) (n : ℕ) :
    Integrable (fun b => ∫ r in Ioc 0 (t : ℝ), altitude z b r.toNNReal ^ n) μ ∧
    (∫ b, (∫ r in Ioc 0 (t : ℝ), altitude z b r.toNNReal ^ n) ∂μ) =
      z.im ^ n * ∫ r in (0 : ℝ)..(t : ℝ), Real.exp (((n : ℝ) ^ 2 - n) * r / 2) := by
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) t)
  let f : ℝ × PathR → ℝ := fun p => altitude z p.2 p.1.toNNReal ^ n
  have hc : Continuous f :=
    ((continuous_altitude z).comp (continuous_snd.prodMk
      ((show Continuous Real.toNNReal by fun_prop).comp continuous_fst))).pow n
  have hi : Integrable f (ν.prod μ) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall (fun r => (altitude_power hb z r.toNNReal n).1), ?_⟩
    have hnorm (r : ℝ) (b : PathR) : ‖f (r,b)‖ = altitude z b r.toNNReal ^ n :=
      Real.norm_of_nonneg (pow_nonneg (altitude_pos _ _ _).le n)
    simp_rw [hnorm, (altitude_power hb z _ n).2]
    exact (show Continuous (fun r : ℝ =>
      z.im ^ n * Real.exp (((n : ℝ) ^ 2 - n) * r.toNNReal / 2)) by
          fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine ⟨hi.integral_prod_right, ?_⟩
  have he := (integral_prod_symm f hi).symm.trans (integral_prod f hi)
  refine he.trans ?_
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact (altitude_power hb z r.toNNReal n).2.trans (by rw [Real.coe_toNNReal _ hr.1.le])

theorem clock_mean (hb : IsBrownianReal (fun t (b : PathR) => b t) μ)
    (z : ℍ) (t : ℝ≥0) :
    Integrable (fun b => (clock z b t : ℝ)) μ ∧
      (∫ b, (clock z b t : ℝ) ∂μ) = z.im ^ 2 * (Real.exp t - 1) := by
  simp_rw [clock_coe, intervalIntegral.integral_of_le t.coe_nonneg]
  obtain ⟨hi, he⟩ := power_time_integral hb z t 2
  refine ⟨hi, he.trans ?_⟩
  norm_num

private theorem time_sq_bound (t : ℝ≥0) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ r in Ioc 0 (t : ℝ), f r) ^ 2 ≤ t * ∫ r in Ioc 0 (t : ℝ), f r ^ 2 := by
  rcases eq_or_lt_of_le t.coe_nonneg with ht | ht
  · simp [← ht]
  let I := Ioc 0 (t : ℝ)
  let a := ∫ r in I, f r
  have h1 : IntegrableOn f I := hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun r => f r ^ 2) I :=
    (hf.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h3 : IntegrableOn (fun _ => a ^ 2) I := integrableOn_const (by simp [I])
  have he : (∫ r in I, 2 * t * a * f r) ≤ ∫ r in I, (t : ℝ) ^ 2 * (f r ^ 2) + a ^ 2 :=
    integral_mono (h1.const_mul _) ((h2.const_mul _).add h3) fun r => by
      nlinarith [sq_nonneg (t * f r - a)]
  rw [integral_const_mul, integral_add (h2.const_mul _) h3, integral_const_mul,
    setIntegral_const, smul_eq_mul] at he
  have hi : volume.real I = t := by rw [Real.volume_real_Ioc_of_le ht.le, sub_zero]
  rw [hi] at he
  apply le_of_mul_le_mul_left _ ht
  change t * a ^ 2 ≤ t * ((t : ℝ) * ∫ r in I, f r ^ 2)
  change 2 * t * a * a ≤ (t : ℝ) ^ 2 * (∫ r in I, f r ^ 2) + t * a ^ 2 at he
  linarith

def clockMajorant (z : ℍ) (t : ℝ) : ℝ :=
  z.im ^ 4 * ∫ r in (0 : ℝ)..t, Real.exp ((((4 : ℕ) : ℝ) ^ 2 - 4) * r / 2)

theorem clock_sq (hb : IsBrownianReal (fun t (b : PathR) => b t) μ)
    (z : ℍ) (t : ℝ≥0) :
    Integrable (fun b => (clock z b t : ℝ) ^ 2) μ ∧
    (∫ b, (clock z b t : ℝ) ^ 2 ∂μ) ≤ t * clockMajorant z t := by
  have hbnd (b : PathR) : (clock z b t : ℝ) ^ 2 ≤
      t * ∫ r in Ioc 0 (t : ℝ), altitude z b r.toNNReal ^ 4 := by
    rw [clock_coe, intervalIntegral.integral_of_le t.coe_nonneg]
    have hc := ((continuous_altitude z).comp (continuous_const (y := b) |>.prodMk
        (show Continuous Real.toNNReal by fun_prop))).pow 2
    have he (a : ℝ) : (a ^ 2) ^ 2 = a ^ 4 := by ring
    refine (time_sq_bound t (fun r => altitude z b r.toNNReal ^ 2) hc).trans_eq ?_
    exact congrArg ((t : ℝ) * ·) (integral_congr_ae (Eventually.of_forall fun r => he _))
  have hc : Continuous (fun b => (clock z b t : ℝ) ^ 2) :=
    (NNReal.continuous_coe.comp ((continuous_clock z).comp
      (continuous_id.prodMk continuous_const))).pow 2
  obtain ⟨hi, he⟩ := power_time_integral hb z t 4
  have h := (hi.const_mul (t : ℝ)).mono_nonneg hc.aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hbnd)
  refine ⟨h, (integral_mono h (hi.const_mul _) hbnd).trans_eq ?_⟩
  rw [integral_const_mul, he]
  rfl

theorem clock_sq_derivative (hb : IsBrownianReal (fun t (b : PathR) => b t) μ)
    (z : ℍ) :
    HasDerivWithinAt (fun x : ℝ => ∫ b, (clock z b x.toNNReal : ℝ) ^ 2 ∂μ)
      0 (Ici 0) 0 := by
  have hc : Continuous (clockMajorant z) := by
    unfold clockMajorant
    exact continuous_const.mul (intervalIntegral.continuous_primitive
      (fun x y => (show Continuous (fun r : ℝ =>
        Real.exp ((((4 : ℕ) : ℝ) ^ 2 - 4) * r / 2)) by fun_prop).intervalIntegrable x y) 0)
  have h0 : clockMajorant z 0 = 0 := by simp [clockMajorant]
  have hl : Tendsto (clockMajorant z) (𝓝[>] 0) (𝓝 0) :=
    (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.trans
      (tendsto_id.mono_right (le_of_eq (congrArg nhds h0)))
  have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext
    simp [lt_iff_le_and_ne, ne_comm]
  rw [hasDerivWithinAt_iff_tendsto_slope, hset]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field, sub_zero]
    simp only [Real.toNNReal_zero, show ∀ b, (clock z b 0 : ℝ) = 0 by simp [clock_coe],
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero, sub_zero]
    exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (le_of_lt hx)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field, sub_zero]
    simp only [Real.toNNReal_zero, show ∀ b, (clock z b 0 : ℝ) = 0 by simp [clock_coe],
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero, sub_zero]
    apply (div_le_iff₀ (show 0 < x from hx)).mpr
    have he := (clock_sq hb z x.toNNReal).2
    rwa [Real.coe_toNNReal x (le_of_lt hx), mul_comm x] at he

end WP.V5.Local.ConformalWitness.AnchoredHull.WienerClock
end

/-! Moments of the horizontal driver at a fixed value of the vertical clock. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.ConformalWitness.AnchoredHull.WienerClock
open WP.Geometry.HyperbolicModel
variable {μ : Measure PathR}

def gaussianFourth : ℝ := ∫ x, x ^ 4 ∂gaussianReal 0 1

theorem gaussian_fourth_scale (t : ℝ≥0) :
    (∫ x, x ^ 4 ∂gaussianReal 0 t) = gaussianFourth * (t : ℝ) ^ 2 := by
  have h : (gaussianReal 0 1).map (fun x => Real.sqrt t * x) = gaussianReal 0 t := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt t.coe_nonneg)
  rw [← h, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow]
  rw [integral_const_mul]
  have he : Real.sqrt t ^ 4 = (t : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt t.coe_nonneg]
  rw [he, mul_comm]
  rfl

theorem horizontal_law (hb : IsBrownianReal (fun t (b : PathR) => b t) μ) (t : ℝ≥0) :
    HasLaw (fun w : PathR => w t - w 0) (gaussianReal 0 t) μ := by
  refine (hb.toIsPreBrownianReal.hasLaw_eval t).congr ?_
  filter_upwards [hb.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw
  change w 0 = 0 at hw
  rw [hw,sub_zero]

theorem horizontal_second (hb : IsBrownianReal (fun t (b : PathR) => b t) μ) (t : ℝ≥0) :
    Integrable (fun w : PathR => (w t - w 0) ^ 2) μ ∧
      (∫ w : PathR, (w t - w 0) ^ 2 ∂μ) = t := by
  have h := horizontal_law hb t
  have hi : Integrable (fun x => x ^ 2) (gaussianReal 0 t) := by
    exact (memLp_two_iff_integrable_sq (by fun_prop)).mp
      (memLp_id_gaussianReal' 2 (by norm_num))
  refine ⟨h.integrable_comp hi, (h.integral_comp hi.aestronglyMeasurable).trans ?_⟩
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := t)
  rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at hv
  simpa using hv

theorem horizontal_fourth (hb : IsBrownianReal (fun t (b : PathR) => b t) μ) (t : ℝ≥0) :
    Integrable (fun w : PathR => (w t - w 0) ^ 4) μ ∧
      (∫ w : PathR, (w t - w 0) ^ 4 ∂μ) = gaussianFourth * (t : ℝ) ^ 2 := by
  have h := horizontal_law hb t
  have hi : Integrable (fun x => x ^ 4) (gaussianReal 0 t) := by
    have hi := (memLp_id_gaussianReal' (μ := 0) (v := t) (↑(4 : ℕ))
      (ENNReal.natCast_ne_top 4)).integrable_norm_pow (by norm_num)
    simpa only [id, Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] using hi
  exact ⟨h.integrable_comp hi,
    (h.integral_comp hi.aestronglyMeasurable).trans (gaussian_fourth_scale t)⟩

end WP.V5.Local.ConformalWitness.AnchoredHull.WienerClock
end

/-! The two displacements have matching second moments and zero
covariance. Their fourth moments have zero right derivative at zero. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.ConformalWitness.AnchoredHull.WienerClock
open WP.Geometry.HyperbolicModel BrownianEstimates
variable {μ : Measure PathR} [IsProbabilityMeasure μ]

theorem dx_clock (z : ℍ) (t : ℝ≥0) (p : PathR × PathR) :
    dx point z t p = p.2 (clock z p.1 t) - p.2 0 := by
  change z.re + (p.2 (clock z p.1 t) - p.2 0) - z.re = _
  rw [add_sub_cancel_left]

theorem dx_even (z : ℍ) (t : ℝ≥0) (n : ℕ) (hn : Even n)
    (F : ℝ≥0 → ℝ) (hi : Integrable (fun b => F (clock z b t)) μ)
    (hm : ∀ s : ℝ≥0, Integrable (fun w : PathR => (w s - w 0) ^ n) μ ∧
      (∫ w : PathR, (w s - w 0) ^ n ∂μ) = F s) :
    Integrable (fun p => dx point z t p ^ n) (μ.prod μ) ∧
      (∫ p, dx point z t p ^ n ∂μ.prod μ) = ∫ b, F (clock z b t) ∂μ := by
  simp_rw [dx_clock]
  let f := fun p : PathR × PathR => (p.2 (clock z p.1 t) - p.2 0) ^ n
  have hc : Continuous f := ((continuous_snd.eval ((continuous_clock z).comp
    (continuous_fst.prodMk continuous_const))).sub (continuous_snd.eval continuous_const)).pow n
  have h : Integrable f (μ.prod μ) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall (fun b => (hm (clock z b t)).1), ?_⟩
    refine hi.congr (Eventually.of_forall fun b => ?_)
    have e (w : PathR) : ‖f (b,w)‖ = (w (clock z b t) - w 0) ^ n :=
      Real.norm_of_nonneg (hn.pow_nonneg _)
    simp_rw [e, (hm _).2]
  refine ⟨h, (integral_prod f h).trans ?_⟩
  exact integral_congr_ae (Eventually.of_forall fun b => (hm (clock z b t)).2)

theorem dx_second (hb : IsBrownianReal (fun t (b : PathR) => b t) μ) (z : ℍ) (t : ℝ≥0) :
    Integrable (fun p => dx point z t p ^ 2) (μ.prod μ) ∧
      (∫ p, dx point z t p ^ 2 ∂μ.prod μ) = z.im ^ 2 * (Real.exp t - 1) := by
  obtain ⟨hi,he⟩ := clock_mean hb z t
  obtain ⟨hx,ex⟩ := dx_even z t 2 (by decide) (fun s => s) hi (horizontal_second hb)
  exact ⟨hx,ex.trans he⟩

theorem dx_fourth (hb : IsBrownianReal (fun t (b : PathR) => b t) μ) (z : ℍ) (t : ℝ≥0) :
    Integrable (fun p => dx point z t p ^ 4) (μ.prod μ) ∧
      (∫ p, dx point z t p ^ 4 ∂μ.prod μ) =
        gaussianFourth * ∫ b, (clock z b t : ℝ) ^ 2 ∂μ := by
  obtain ⟨hx,ex⟩ := dx_even z t 4 (by decide) (fun s => gaussianFourth * (s : ℝ) ^ 2)
    ((clock_sq hb z t).1.const_mul _) (horizontal_fourth hb)
  exact ⟨hx,ex.trans (integral_const_mul _ _)⟩

private theorem to_L2 {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : X → ℝ}
    (hm : Measurable f) (hi : Integrable (fun x => f x ^ 2) ν) : MemLp f 2 ν :=
  (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi

theorem point_moments (hb : IsBrownianReal (fun t (b : PathR) => b t) μ) :
    PointMoments (μ.prod μ) point := by
  have hx (z : ℍ) (t : ℝ≥0) : MemLp (dx point z t) 2 (μ.prod μ) := by
    refine to_L2 ?_ (dx_second hb z t).1
    exact (((UpperHalfPlane.continuous_re.comp ((continuous_point z).comp
      (continuous_id.prodMk continuous_const))).sub continuous_const)).measurable
  have hy (z : ℍ) (t : ℝ≥0) : MemLp (dy point z t) 2 (μ.prod μ) := by
    refine to_L2 ?_ ((vertical_second hb z t).1.comp_fst μ)
    exact (((UpperHalfPlane.continuous_im.comp ((continuous_point z).comp
      (continuous_id.prodMk continuous_const))).sub continuous_const)).measurable
  have hmean (z : ℍ) (t : ℝ≥0) (b : PathR) :
      (∫ w, dx point z t (b,w) ∂μ) = 0 := by
    simp_rw [dx_clock]
    exact (horizontal_law hb (clock z b t)).integral_eq.trans integral_id_gaussianReal
  have lift (g : PathR → ℝ) : (∫ p, g p.1 ∂μ.prod μ) = ∫ b, g b ∂μ := by
    rw [integral_fun_fst, probReal_univ, one_smul]
  refine ⟨fun z t => (hx z t).integrable (by norm_num),
    fun z t => (vertical_mean hb z t).1.comp_fst μ, fun z t => (dx_second hb z t).1,
    fun z t => (vertical_second hb z t).1.comp_fst μ, fun z t => (dx_fourth hb z t).1,
    fun z t => (vertical_fourth hb z t).1.comp_fst μ, ?_, ?_, ?_,
    fun z t => (dx_second hb z t).2, ?_, ?_, ?_⟩
  · intro z t
    rw [integral_prod _ ((hx z t).integrable (by norm_num))]
    simp_rw [hmean, integral_zero]
  · intro z t
    exact (lift (fun b => altitude z b t - z.im)).trans (vertical_mean hb z t).2
  · intro z t
    have hi : Integrable (fun p => dx point z t p * dy point z t p) (μ.prod μ) :=
      (hx z t).integrable_mul (hy z t)
    rw [integral_prod _ hi]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun b => ?_)
    change (∫ w, dx point z t (b,w) * (altitude z b t - z.im) ∂μ) = 0
    rw [integral_mul_const, hmean, zero_mul]
  · intro z t
    exact (lift (fun b => (altitude z b t - z.im) ^ 2)).trans (vertical_second hb z t).2
  · intro z
    have h := (clock_sq_derivative hb z).const_mul gaussianFourth
    rw [mul_zero] at h
    exact h.congr (fun _ _ => (dx_fourth hb z _).2) (dx_fourth hb z _).2
  · intro z
    exact (vertical_fourth_derivative hb z).congr
      (fun r _ => lift (fun b => (altitude z b r.toNNReal - z.im) ^ 4))
      (lift (fun b => (altitude z b (0 : ℝ).toNNReal - z.im) ^ 4))

end WP.V5.Local.ConformalWitness.AnchoredHull.WienerClock
end

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.ConformalWitness.AnchoredHull.WienerClock
open WP.Geometry.HyperbolicModel

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local instance : MeasurableSpace (NativeBrownianPath Γ) := borel (NativeBrownianPath Γ)
local instance : BorelSpace (NativeBrownianPath Γ) := ⟨rfl⟩

/-- An infinite lifetime process with the quotient generator for any
torsion-free discrete action, from two independent Wiener paths. -/
def fromWiener (ν : Measure PathR) [IsProbabilityMeasure ν]
    (hb : IsBrownianReal (fun t (b : PathR) => b t) ν) : NativeBrownianLaw Γ :=
  NativeBrownianLaw.of_pointMoments Γ (ν.prod ν) point (trajectory Γ)
    (fun t => (point_joint_continuous t).measurable)
    (fun z => (continuous_trajectory Γ z).measurable)
    (fun _ _ _ => rfl) (fun z => Eventually.of_forall (point_zero z))
    (point_markov Γ hb) (point_moments hb)

open WP.Probability.Wiener

/-- The probability here is the continuous realization of the
Gaussian projective family from the pinned standard Wiener theorem. -/
def standardNativeBrownian : NativeBrownianLaw Γ :=
  fromWiener Γ standardWienerPathLaw.toMeasure coordinate_isBrownian_standardWienerPathLaw

end WP.V5.Local.ConformalWitness.AnchoredHull.WienerClock
