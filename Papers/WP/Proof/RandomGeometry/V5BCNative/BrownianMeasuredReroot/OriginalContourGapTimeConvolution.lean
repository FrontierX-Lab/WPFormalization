import Mathlib.MeasureTheory.Function.JacobianOneDim
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalRadialRerootGapDensity

/-! Physical-time convolution of the original excursion gap density. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WP.V5.Brownian.MeasuredReroot

private def gapCoordinate (a b u : ℝ) : ℝ := b * u - a / u

private def reciprocalCoordinate (a b u : ℝ) : ℝ := a / (b * u)

private theorem gapCoordinate_deriv (a b : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (gapCoordinate a b) (b + a / u ^ 2) u := by
  unfold gapCoordinate
  convert ((hasDerivAt_id u).const_mul b).sub
    ((hasDerivAt_const u a).div (hasDerivAt_id u) hu.ne') using 1
  · rfl
  · simp [sub_neg_eq_add, neg_div]

private theorem gapCoordinate_inj {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    InjOn (gapCoordinate a b) (Ioi 0) := by
  apply StrictMonoOn.injOn
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hd : a / y ≤ a / x := div_le_div_of_nonneg_left ha.le hx' hxy.le
  dsimp only [gapCoordinate]
  linarith only [mul_lt_mul_of_pos_left hxy hb, hd]

private theorem gapCoordinate_image {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gapCoordinate a b '' Ioi 0 = univ := by
  refine eq_univ_of_forall ?_
  intro z
  let d := Real.sqrt (z ^ 2 + 4 * a * b)
  have hd : d ^ 2 = z ^ 2 + 4 * a * b :=
    Real.sq_sqrt (by positivity)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hz : 0 < z + d := by
    by_contra! h
    have hdz : d ≤ -z := by linarith
    have hsq : d ^ 2 ≤ (-z) ^ 2 := by
      nlinarith only [mul_nonneg (show 0 ≤ -z - d by linarith)
        (show 0 ≤ -z + d by linarith)]
    nlinarith only [hd, hsq, mul_pos ha hb]
  let u := (z + d) / (2 * b)
  have hu : 0 < u := div_pos hz (by positivity)
  have huEq : 2 * b * u = z + d := by
    dsimp only [u]
    field_simp
  have hquad : b * u ^ 2 - z * u - a = 0 := by
    apply (mul_eq_zero.mp (show 4 * b * (b * u ^ 2 - z * u - a) = 0 by
      calc
        _ = (2 * b * u - z) ^ 2 - (z ^ 2 + 4 * a * b) := by ring
        _ = 0 := by rw [huEq, add_sub_cancel_left, hd, sub_self])).resolve_left
    positivity
  refine ⟨u, hu, ?_⟩
  unfold gapCoordinate
  have hr : b * u - z = a / u := (eq_div_iff hu.ne').mpr (by
    linear_combination hquad)
  linarith only [hr]

private theorem reciprocalCoordinate_pos {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) : 0 < reciprocalCoordinate a b u := div_pos ha (mul_pos hb hu)

private theorem reciprocalCoordinate_invol {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) : reciprocalCoordinate a b (reciprocalCoordinate a b u) = u := by
  unfold reciprocalCoordinate
  field_simp [ha.ne', hb.ne', hu.ne']

private theorem reciprocalCoordinate_image {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    reciprocalCoordinate a b '' Ioi 0 = Ioi 0 := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact reciprocalCoordinate_pos ha hb hv
  · intro hu
    exact ⟨reciprocalCoordinate a b u, reciprocalCoordinate_pos ha hb hu,
      reciprocalCoordinate_invol ha hb hu⟩

private theorem reciprocalCoordinate_inj {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    InjOn (reciprocalCoordinate a b) (Ioi 0) := by
  intro u hu v hv h
  rw [← reciprocalCoordinate_invol ha hb (show 0 < u from hu),
    ← reciprocalCoordinate_invol ha hb (show 0 < v from hv), h]

private theorem reciprocalCoordinate_deriv {a b u : ℝ} (hb : 0 < b) (hu : 0 < u) :
    HasDerivAt (reciprocalCoordinate a b) (-(a / b / u ^ 2)) u := by
  unfold reciprocalCoordinate
  convert (hasDerivAt_const u a).div ((hasDerivAt_id u).const_mul b)
    (mul_pos hb hu).ne' using 1
  · rfl
  · simp only [id_eq, mul_one, zero_mul, zero_sub]
    field_simp [hb.ne', hu.ne']

private theorem gapCoordinate_reciprocal {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) :
    gapCoordinate a b (reciprocalCoordinate a b u) = -gapCoordinate a b u := by
  unfold gapCoordinate reciprocalCoordinate
  field_simp [ha.ne', hb.ne', hu.ne']
  ring

private theorem integral_gapCoordinate_weight {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (g : ℝ → ℝ) (hg : Measurable g) (hi : Integrable g)
    (hEven : ∀ z, g (-z) = g z) (hNonneg : ∀ z, 0 ≤ g z) :
    (∫ u in Ioi 0, (1 + (u ^ 2)⁻¹) * g (gapCoordinate a b u)) =
      (a + b) / (2 * a * b) * ∫ z, g z := by
  let m := volume.restrict (Ioi (0 : ℝ))
  let f (u : ℝ) := g (gapCoordinate a b u)
  let w (u : ℝ) := (b + a / u ^ 2) * f u
  let f₂ (u : ℝ) := (u ^ 2)⁻¹ * f u
  have hDiff u (hu : u ∈ Ioi (0 : ℝ)) := (gapCoordinate_deriv a b hu).hasDerivWithinAt
    (s := Ioi (0 : ℝ))
  have hJac {u : ℝ} (hu : 0 < u) : |b + a / u ^ 2| • g (gapCoordinate a b u) = w u := by
    rw [abs_of_pos (by positivity)]
    rfl
  have hAE := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))
  have hDom : Integrable w m := by
    have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hDiff (gapCoordinate_inj ha hb) g).mp (by simpa [gapCoordinate_image ha hb] using hi)
    exact h.congr (hAE.mono fun u hu => hJac hu)
  have hId : (∫ z, g z) = ∫ u, w u ∂m := by
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hDiff (gapCoordinate_inj ha hb) g
    rw [gapCoordinate_image ha hb, Measure.restrict_univ] at h
    exact h.trans (integral_congr_ae (hAE.mono fun u hu => hJac hu))
  have hMeas : Measurable f := hg.comp (by unfold gapCoordinate; fun_prop)
  have hMeas₂ : Measurable f₂ := (by fun_prop : Measurable (fun u : ℝ => (u ^ 2)⁻¹)).mul hMeas
  have hf : Integrable f m :=
    (hDom.const_mul b⁻¹).mono' hMeas.aestronglyMeasurable (hAE.mono fun u hu => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hNonneg _)]
      change f u ≤ b⁻¹ * ((b + a / u ^ 2) * f u)
      rw [le_inv_mul_iff₀ hb]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (hNonneg _))
  have hf₂ : Integrable f₂ m :=
    (hDom.const_mul a⁻¹).mono' hMeas₂.aestronglyMeasurable (hAE.mono fun u hu => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (hNonneg _))]
      change (u ^ 2)⁻¹ * f u ≤ a⁻¹ * ((b + a / u ^ 2) * f u)
      rw [le_inv_mul_iff₀ ha, ← mul_assoc, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hb.le) (hNonneg _))
  have hRec : (∫ u, f u ∂m) = a / b * ∫ u, f₂ u ∂m := by
    have h := integral_image_eq_integral_abs_deriv_smul
      (f := reciprocalCoordinate a b) measurableSet_Ioi
      (fun u hu => (reciprocalCoordinate_deriv hb hu).hasDerivWithinAt)
      (reciprocalCoordinate_inj ha hb) f
    rw [reciprocalCoordinate_image ha hb] at h
    refine h.trans ((integral_congr_ae (hAE.mono fun u hu => ?_)).trans (integral_const_mul _ _))
    have hu' : 0 < u := hu
    dsimp only [f, f₂, smul_eq_mul]
    rw [gapCoordinate_reciprocal ha hb hu', hEven, abs_neg, abs_of_pos (by positivity)]
    rw [div_eq_mul_inv]
    ring
  have hWeight : (∫ z, g z) = b * (∫ u, f u ∂m) + a * ∫ u, f₂ u ∂m := by
    rw [hId]
    calc
      _ = ∫ u, b * f u + a * f₂ u ∂m := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun u => by
          dsimp [w, f₂]
          rw [div_eq_mul_inv]
          ring
      _ = _ := by rw [integral_add (hf.const_mul b) (hf₂.const_mul a), integral_const_mul,
        integral_const_mul]
  calc
    _ = ∫ u, f u + f₂ u ∂m := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun u => by simp [f, f₂, add_mul]
    _ = _ := by
      rw [integral_add hf hf₂, hWeight, hRec]
      field_simp [ha.ne', hb.ne']
      ring

private def partitionTime (T u : ℝ) : ℝ := T * u ^ 2 / (1 + u ^ 2)

private theorem partitionTime_compl (T u : ℝ) :
    T - partitionTime T u = T / (1 + u ^ 2) := by
  have hd : 0 < 1 + u ^ 2 := by positivity
  unfold partitionTime
  field_simp
  ring

private theorem partitionTime_image {T : ℝ} (hT : 0 < T) :
    partitionTime T '' Ioi 0 = Ioo 0 T := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : 0 < u := hu
    refine ⟨by unfold partitionTime; positivity, sub_pos.mp ?_⟩
    rw [partitionTime_compl]
    positivity
  · intro ht
    have h0 : 0 < t := ht.1
    have hd : 0 < T - t := sub_pos.mpr ht.2
    let u := Real.sqrt (t / (T - t))
    have hu : 0 < u := Real.sqrt_pos_of_pos (div_pos h0 hd)
    have hu2 : u ^ 2 = t / (T - t) := Real.sq_sqrt (div_pos h0 hd).le
    refine ⟨u, hu, ?_⟩
    unfold partitionTime
    rw [hu2]
    have hsum : 0 < 1 + t / (T - t) := by positivity
    field_simp
    ring

private theorem partitionTime_inj {T : ℝ} (hT : 0 < T) :
    InjOn (partitionTime T) (Ioi 0) := by
  apply StrictMonoOn.injOn
  intro u hu v hv huv
  have hu' : 0 < u := hu
  have hv' : 0 < v := hv
  have hsum : 0 < v + u := by positivity
  have hs : u ^ 2 < v ^ 2 := by nlinarith only [mul_pos (sub_pos.mpr huv) hsum]
  rw [← sub_lt_sub_iff_left T, partitionTime_compl, partitionTime_compl]
  exact div_lt_div_of_pos_left hT (by positivity) (by linarith only [hs])

private theorem partitionTime_deriv (T u : ℝ) :
    HasDerivAt (partitionTime T) (2 * T * u / (1 + u ^ 2) ^ 2) u := by
  have hSquare := (hasDerivAt_id u).pow 2
  have hd : 0 < 1 + u ^ 2 := by positivity
  unfold partitionTime
  convert (hSquare.const_mul T).div (hSquare.const_add 1) hd.ne' using 1
  · rfl
  · simp only [Nat.cast_ofNat, Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, mul_one]
    ring

private def timeGapHalfDensity (T d : ℝ) : ℝ :=
  d / (T * Real.sqrt (2 * Real.pi * T)) * Real.exp (-(d ^ 2) / (2 * T))

private theorem contourGapDensity_eq_twice_timeDensity (T : ℝ≥0) (d : ℝ) :
    contourGapDensity T d = 2 * timeGapHalfDensity (T : ℝ) d := by
  unfold contourGapDensity timeGapHalfDensity gaussianPDFReal
  rw [sub_zero]
  ring

private theorem timeGapHalfDensity_partition {T a b u : ℝ}
    (hT : 0 < T) (hu : 0 < u) :
    (2 * T * u / (1 + u ^ 2) ^ 2) *
        (timeGapHalfDensity (partitionTime T u) a *
          timeGapHalfDensity (T - partitionTime T u) b) =
      (a * b / (Real.pi * T ^ 2) * Real.exp (-((a + b) ^ 2) / (2 * T))) *
        ((1 + (u ^ 2)⁻¹) * Real.exp (-(2 * T)⁻¹ * (gapCoordinate a b u) ^ 2)) := by
  let R := Real.sqrt (1 + u ^ 2)
  let K := Real.sqrt (2 * Real.pi * T)
  have hd : 0 < 1 + u ^ 2 := by positivity
  have hR : 0 < R := Real.sqrt_pos_of_pos hd
  have hK : 0 < K := Real.sqrt_pos_of_pos (by positivity)
  have hR2 : R ^ 2 = 1 + u ^ 2 := Real.sq_sqrt hd.le
  have hK2 : K ^ 2 = 2 * Real.pi * T := Real.sq_sqrt (by positivity)
  have hRootA : Real.sqrt (2 * Real.pi * (T * u ^ 2 / (1 + u ^ 2))) = K * u / R := by
    rw [show 2 * Real.pi * (T * u ^ 2 / (1 + u ^ 2)) =
        ((2 * Real.pi * T) * u ^ 2) / (1 + u ^ 2) by ring]
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hu.le]
  have hRootB : Real.sqrt (2 * Real.pi * (T / (1 + u ^ 2))) = K / R := by
    rw [show 2 * Real.pi * (T / (1 + u ^ 2)) = (2 * Real.pi * T) / (1 + u ^ 2) by ring,
      Real.sqrt_div (by positivity)]
  have hExponent :
      -(a ^ 2) / (2 * (T * u ^ 2 / (1 + u ^ 2))) + -(b ^ 2) / (2 * (T / (1 + u ^ 2))) =
        -((a + b) ^ 2) / (2 * T) + -(2 * T)⁻¹ * (gapCoordinate a b u) ^ 2 := by
    unfold gapCoordinate
    field_simp [hT.ne', hu.ne', hd.ne']
    ring
  have hFactor :
      (2 * T * u / (1 + u ^ 2) ^ 2) *
        (a / (T * u ^ 2 / (1 + u ^ 2) * (K * u / R)) *
          (b / (T / (1 + u ^ 2) * (K / R)))) =
        (a * b / (Real.pi * T ^ 2)) * (1 + (u ^ 2)⁻¹) := by
    field_simp [hT.ne', hu.ne', hd.ne', hR.ne', hK.ne', Real.pi_ne_zero]
    ring_nf
    rw [hR2, hK2]
    ring
  rw [partitionTime_compl]
  unfold timeGapHalfDensity partitionTime
  rw [hRootA, hRootB]
  calc
    _ = ((2 * T * u / (1 + u ^ 2) ^ 2) *
        (a / (T * u ^ 2 / (1 + u ^ 2) * (K * u / R)) *
          (b / (T / (1 + u ^ 2) * (K / R))))) *
          Real.exp (-(a ^ 2) / (2 * (T * u ^ 2 / (1 + u ^ 2))) +
            -(b ^ 2) / (2 * (T / (1 + u ^ 2)))) := by rw [Real.exp_add]; ring
    _ = _ := by rw [hFactor, hExponent, Real.exp_add]; ring

private theorem timeGapHalfDensity_convolution {T a b : ℝ}
    (hT : 0 < T) (ha : 0 < a) (hb : 0 < b) :
    (∫ t in Ioo 0 T, timeGapHalfDensity t a * timeGapHalfDensity (T - t) b) =
      timeGapHalfDensity T (a + b) := by
  let g (z : ℝ) := Real.exp (-(2 * T)⁻¹ * z ^ 2)
  let c := a * b / (Real.pi * T ^ 2) * Real.exp (-((a + b) ^ 2) / (2 * T))
  have hg : Measurable g := by unfold g; fun_prop
  have hi : Integrable g := integrable_exp_neg_mul_sq (by positivity)
  have hEven (z : ℝ) : g (-z) = g z := by simp [g]
  have hPositive (z : ℝ) : 0 ≤ g z := (Real.exp_pos _).le
  have hSub := integral_image_eq_integral_abs_deriv_smul
    (f := partitionTime T) measurableSet_Ioi
    (fun u _ => (partitionTime_deriv T u).hasDerivWithinAt)
    (partitionTime_inj hT) (fun t => timeGapHalfDensity t a * timeGapHalfDensity (T - t) b)
  rw [partitionTime_image hT] at hSub
  rw [hSub]
  calc
    _ = ∫ u in Ioi 0, c * ((1 + (u ^ 2)⁻¹) * g (gapCoordinate a b u)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
      have hu' : 0 < u := hu
      rw [abs_of_pos (by positivity), smul_eq_mul]
      exact timeGapHalfDensity_partition hT hu'
    _ = c * ((a + b) / (2 * a * b) * ∫ z, g z) := by
      rw [integral_const_mul, integral_gapCoordinate_weight ha hb g hg hi hEven hPositive]
    _ = _ := by
      have hRoot : Real.pi / (2 * T)⁻¹ = 2 * Real.pi * T := by rw [div_inv_eq_mul]; ring
      have hK : 0 < Real.sqrt (2 * Real.pi * T) := Real.sqrt_pos_of_pos (by positivity)
      dsimp only [g]
      rw [integral_gaussian, hRoot]
      unfold c timeGapHalfDensity
      field_simp [ha.ne', hb.ne', hT.ne', Real.pi_ne_zero, hK.ne']
      ring_nf
      exact Real.sq_sqrt (by positivity)

/-- Integrating the two original positive-distance contour gap factors over the physical
split time yields twice the single joined factor. The factor two is the exact conversion
between the bridge-minimum gap density and the Brownian first-passage density. -/
theorem contourGapDensity_time_convolution {T a b : ℝ} (hT : 0 < T) (ha : 0 < a)
    (hb : 0 < b) :
    (∫ t in Ioo 0 T, contourGapDensity (Real.toNNReal t) a *
        contourGapDensity (Real.toNNReal (T - t)) b) =
      2 * contourGapDensity (Real.toNNReal T) (a + b) := by
  rw [contourGapDensity_eq_twice_timeDensity, Real.coe_toNNReal T hT.le]
  calc
    _ = ∫ t in Ioo 0 T, 4 * (timeGapHalfDensity t a * timeGapHalfDensity (T - t) b) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := T))]
        with t ht
      rw [contourGapDensity_eq_twice_timeDensity, contourGapDensity_eq_twice_timeDensity,
        Real.coe_toNNReal t (le_of_lt ht.1), Real.coe_toNNReal (T - t) (sub_nonneg.mpr ht.2.le)]
      ring
    _ = _ := by rw [integral_const_mul, timeGapHalfDensity_convolution hT ha hb]; ring

end WP.V5.Brownian.MeasuredReroot
