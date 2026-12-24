import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentTraceLimits
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualFiveComponentDensityReflection
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-! Reflection of the actual contour parametrizations and oriented analytic Cauchy kernels. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle Filter MeasureTheory PainleveCauchyActual Set
open scoped ComplexConjugate Topology

private theorem neg_fourier_one (θ : AddCircle (1 : ℝ)) :
    fourier 1 (-θ) = conj (fourier 1 θ) := by
  simpa only [fourier_apply, one_zsmul] using (fourier_neg' (n := 1) (x := θ))

theorem kapaevMatchingCircle_conj (a R : ℝ) (θ : AddCircle (1 : ℝ)) :
    kapaevMatchingCircle a R (-θ) = conj (kapaevMatchingCircle a R θ) := by
  unfold kapaevMatchingCircle circleCauchyPoint
  rw [neg_fourier_one]
  simp only [map_add, map_mul, map_neg, map_ofNat, conj_ofReal]

theorem kapaevAiryLeftHalfDirection_conj (ε : ℝ) :
    kapaevAiryLeftHalfDirection (-ε) = conj (kapaevAiryLeftHalfDirection ε) := by
  simp only [kapaevAiryLeftHalfDirection, neg_mul, neg_div, ofReal_neg, map_add, map_div₀,
    map_one, map_ofNat, map_mul, conj_ofReal, conj_I]
  ring

theorem kapaevAiryScaledLeftRay_conj (a ε r : ℝ) :
    kapaevAiryScaledLeftRay a (-ε) r = conj (kapaevAiryScaledLeftRay a ε r) := by
  simp only [kapaevAiryScaledLeftRay, kapaevAiryLeftHalfDirection_conj, map_mul, map_sub,
    map_pow, map_ofNat, conj_ofReal]

theorem saddleContourDeriv_conj (a q : ℝ) :
    saddleContourDeriv a (-q) = -conj (saddleContourDeriv a q) := by
  have h := (saddleContour_hasDerivAt a (-q)).scomp q (hasDerivAt_id q).neg
  have h' := Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    q (saddleContour_hasDerivAt a q)
  have hEq : (fun q : ℝ => saddleContour a (-q)) =ᶠ[𝓝 q] fun q => conj (saddleContour a q) :=
    Eventually.of_forall fun q => saddleContour_conj a q
  have he := h.unique (h'.congr_of_eventuallyEq hEq)
  change (-1 : ℝ) • saddleContourDeriv a (-q) = conj (saddleContourDeriv a q) at he
  simpa only [neg_smul, one_smul, neg_eq_iff_eq_neg] using he

theorem kapaevG_conj_of_shift_arg_ne_pi (a : ℝ) {z : ℂ} (hz : (z + 2 * (a : ℂ)).arg ≠ Real.pi) :
    kapaevG a (conj z) = conj (kapaevG a z) := by
  let w := z + 2 * (a : ℂ)
  have hAdd : conj z + 2 * (a : ℂ) = conj w := by
    simp only [w, map_add, map_mul, map_ofNat, conj_ofReal]
  have hRoot : PainleveInfinityActual.branchRoot (conj w) =
      conj (PainleveInfinityActual.branchRoot w) := by
    simpa only [PainleveInfinityActual.branchRoot, map_div₀, conj_ofReal, map_one, map_ofNat] using
      Complex.conj_cpow w (1 / 2 : ℂ) hz
  rw [kapaevG_root_form, kapaevG_root_form, hAdd, hRoot]
  simp only [map_sub, map_mul, map_div₀, map_ofNat, map_pow, conj_ofReal]
  rfl

theorem kapaevExteriorHalfPhase_conj {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    kapaevExteriorHalfPhase a (-1) r = conj (kapaevExteriorHalfPhase a 1 r) := by
  unfold kapaevExteriorHalfPhase
  rw [kapaevAiryScaledLeftRay_conj, kapaevG_conj_of_shift_arg_ne_pi, ← map_neg, exp_conj]
  intro h
  have hi := (arg_eq_pi_iff.mp h).2
  have hZ : kapaevAiryScaledLeftRay a 1 r + 2 * (a : ℂ) =
      ((a * r : ℝ) : ℂ) * kapaevAiryLeftHalfDirection 1 ^ 2 := by
    push_cast
    unfold kapaevAiryScaledLeftRay
    ring
  have hI : (((a * r : ℝ) : ℂ) * kapaevAiryLeftHalfDirection 1 ^ 2).im =
      a * r * (Real.sqrt 3 / 2) := by
    rw [pow_two]
    simp [kapaevAiryLeftHalfDirection, Complex.mul_im, Complex.mul_re]
    ring_nf
    exact Or.inl trivial
  rw [hZ, hI] at hi
  exact (show a * r * (Real.sqrt 3 / 2) ≠ 0 by positivity) hi

theorem kapaevSaddleHalfPhase_conj {a : ℝ} (ha : 0 < a) (q : ℝ) :
    kapaevSaddleHalfPhase a (-q) = conj (kapaevSaddleHalfPhase a q) := by
  unfold kapaevSaddleHalfPhase
  rw [saddleContour_conj, kapaevG_conj_of_shift_arg_ne_pi, exp_conj]
  intro h
  have hRe := (arg_eq_pi_iff.mp h).1
  simp only [add_re, Complex.mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero,
    sub_zero] at hRe
  linarith [saddleContour_re_lower ha q]

theorem kapaevPositiveAiryTailHalfPhase_conj {a ρ s : ℝ}
    (h : KapaevMixedContourScale a ρ) (hs : s ∈ Ioo 0 (3 - ρ)) :
    conj (kapaevPositiveAiryTailHalfPhase a ρ s) = kapaevPositiveAiryTailHalfPhase a ρ s := by
  unfold kapaevPositiveAiryTailHalfPhase
  rw [← exp_conj]
  have hs' : 0 < a * (ρ + s) := mul_pos h.positiveScale (add_pos h.positiveRadius hs.1)
  have hZ : kapaevPositiveAiryTailPoint a ρ s + 2 * (a : ℂ) =
      ((a * (ρ + s) : ℝ) : ℂ) := by
    rw [kapaevPositiveAiryTailPoint_eq, sub_add_cancel]
  have hn : (kapaevPositiveAiryTailPoint a ρ s + 2 * (a : ℂ)).arg ≠ Real.pi := by
    intro hArg
    have hR := (arg_eq_pi_iff.mp hArg).1
    rw [hZ, ofReal_re] at hR
    exact (not_lt_of_ge hs'.le) hR
  rw [← kapaevG_conj_of_shift_arg_ne_pi a hn]
  rw [show conj (kapaevPositiveAiryTailPoint a ρ s) = kapaevPositiveAiryTailPoint a ρ s by
    exact conj_ofReal _]

private theorem offContourCauchyIntegral_reflect {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {e : T ≃ᵐ T} (he : MeasurePreserving e μ μ) {γ γ' f f' : T → ℂ} {c z : ℂ}
    (hγ : ∀ t, γ' t = conj (γ (e t)))
    (hf : f' =ᵐ[μ] fun t => c * conj (f (e t))) :
    offContourCauchyIntegral μ γ' f' z = c * conj (offContourCauchyIntegral μ γ f (conj z)) := by
  unfold offContourCauchyIntegral
  calc
    _ = ∫ t, c * conj (f (e t) / (γ (e t) - conj z)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf] with t ht
      rw [ht, hγ t, map_div₀, map_sub, conj_conj, mul_div_assoc]
    _ = ∫ t, c * conj (f t / (γ t - conj z)) ∂μ :=
      he.integral_comp' (fun t => c * conj (f t / (γ t - conj z)))
    _ = _ := by rw [integral_const_mul, integral_conj]

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := haarAddCircle

private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

private theorem conj_cauchyFactor_inv : conj cauchyFactor⁻¹ = -cauchyFactor⁻¹ := by
  simp only [map_inv₀, cauchyFactor, map_mul, map_ofNat, conj_ofReal, conj_I, mul_neg, inv_neg]

/-- Signed reflection of the true densities reflects the entire physical Cauchy transform. -/
theorem kapaevFiveComponentCauchy_reflect {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevFiveComponentDensity ρ) (z : ℂ) :
    kapaevFiveComponentCauchy a ρ (kapaevFiveComponentReflectedDensity f) z =
      conj (kapaevFiveComponentCauchy a ρ f (conj z)) := by
  let g := kapaevFiveComponentReflectedDensity f
  let C (d : KapaevFiveComponentDensity ρ) (θ : AddCircle (1 : ℝ)) : ℂ :=
    (((a * ρ : ℝ) : ℂ) * fourier 1 θ) * d.1.1.1 θ
  let P (d : KapaevFiveComponentDensity ρ) (s : ℝ) : ℂ :=
    ((a : ℂ) * kapaevAiryLeftHalfDirection 1 ^ 2) *
      (kapaevExteriorHalfPhase a 1 (ρ + s) * d.1.1.2.1 s)
  let M (d : KapaevFiveComponentDensity ρ) (s : ℝ) : ℂ :=
    ((a : ℂ) * kapaevAiryLeftHalfDirection (-1) ^ 2) *
      (kapaevExteriorHalfPhase a (-1) (ρ + s) * d.1.1.2.2 s)
  let S (d : KapaevFiveComponentDensity ρ) (q : ℝ) : ℂ :=
    (saddleContourDeriv a q * kapaevSaddleHalfPhase a q) * d.1.2 q
  let R (d : KapaevFiveComponentDensity ρ) (s : ℝ) : ℂ :=
    (a : ℂ) * (kapaevPositiveAiryTailHalfPhase a ρ s * d.2 s)
  let γC := kapaevMatchingCircle a (a * ρ)
  let γP := fun s : ℝ => kapaevAiryScaledLeftRay a 1 (ρ + s)
  let γM := fun s : ℝ => kapaevAiryScaledLeftRay a (-1) (ρ + s)
  let γS := saddleContour a
  let γR := kapaevPositiveAiryTailPoint a ρ
  have hC : offContourCauchyIntegral angularMeasure γC (C g) z =
      conj (offContourCauchyIntegral angularMeasure γC (C f) (conj z)) := by
    have hIntegral := offContourCauchyIntegral_reflect
      (e := MeasurableEquiv.neg (AddCircle (1 : ℝ)))
      (Measure.measurePreserving_neg angularMeasure) (γ := γC) (γ' := γC)
      (f := C f) (f' := C g) (z := z) (c := 1) (fun θ => by
        change γC θ = conj (γC (-θ))
        change kapaevMatchingCircle a (a * ρ) θ =
          conj (kapaevMatchingCircle a (a * ρ) (-θ))
        rw [kapaevMatchingCircle_conj, conj_conj]) (by
      filter_upwards [kapaevFiveComponentReflectedDensity_circle_ae f] with θ hθ
      change C g θ = 1 * conj (C f (-θ))
      unfold C
      rw [show g.1.1.1 θ = conj (f.1.1.1 (-θ)) from hθ, neg_fourier_one]
      simp only [map_mul, conj_ofReal, conj_conj, one_mul])
    simpa only [one_mul] using hIntegral
  have hDir : kapaevAiryLeftHalfDirection (-1) = conj (kapaevAiryLeftHalfDirection 1) :=
    kapaevAiryLeftHalfDirection_conj 1
  have hrSphere (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : 0 < ρ + s := add_pos h.positiveRadius hs
  have hP : offContourCauchyIntegral rayMeasure γP (P g) z =
      -conj (offContourCauchyIntegral rayMeasure γM (M f) (conj z)) := by
    have hIntegral := offContourCauchyIntegral_reflect (e := MeasurableEquiv.refl ℝ)
      (MeasurePreserving.id rayMeasure) (γ := γM) (γ' := γP) (f := M f) (f' := P g)
      (z := z) (c := -1) (fun s => by
        change kapaevAiryScaledLeftRay a 1 (ρ + s) = conj (kapaevAiryScaledLeftRay a (-1) (ρ + s))
        rw [kapaevAiryScaledLeftRay_conj a 1 (ρ + s), conj_conj]) (by
      filter_upwards [kapaevFiveComponentReflectedDensity_leftPositive_ae f,
        ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))]
        with s hRefl hs
      change P g s = (-1) * conj (M f s)
      unfold P M
      rw [show g.1.1.2.1 s = -conj (f.1.1.2.2 s) from hRefl, hDir,
        kapaevExteriorHalfPhase_conj h.positiveScale (hrSphere s hs)]
      simp only [map_mul, map_pow, conj_conj, conj_ofReal, mul_neg, neg_one_mul])
    simpa only [neg_one_mul] using hIntegral
  have hM : offContourCauchyIntegral rayMeasure γM (M g) z =
      -conj (offContourCauchyIntegral rayMeasure γP (P f) (conj z)) := by
    have hIntegral := offContourCauchyIntegral_reflect (e := MeasurableEquiv.refl ℝ)
      (MeasurePreserving.id rayMeasure) (γ := γP) (γ' := γM) (f := P f) (f' := M g)
      (z := z) (c := -1) (fun s => kapaevAiryScaledLeftRay_conj a 1 (ρ + s)) (by
      filter_upwards [kapaevFiveComponentReflectedDensity_leftNegative_ae f,
        ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))]
        with s hRefl hs
      change M g s = (-1) * conj (P f s)
      unfold P M
      rw [show g.1.1.2.2 s = -conj (f.1.1.2.1 s) from hRefl, hDir,
        kapaevExteriorHalfPhase_conj h.positiveScale (hrSphere s hs)]
      simp only [map_mul, map_pow, conj_ofReal, mul_neg, neg_one_mul])
    simpa only [neg_one_mul] using hIntegral
  have hS : offContourCauchyIntegral volume γS (S g) z =
      -conj (offContourCauchyIntegral volume γS (S f) (conj z)) := by
    have hIntegral := offContourCauchyIntegral_reflect (e := MeasurableEquiv.neg ℝ)
      (Measure.measurePreserving_neg (volume : Measure ℝ)) (γ := γS) (γ' := γS)
      (f := S f) (f' := S g) (z := z) (c := -1) (fun q => by
        change saddleContour a q = conj (saddleContour a (-q))
        rw [saddleContour_conj a q, conj_conj]) (by
      filter_upwards [kapaevFiveComponentReflectedDensity_saddle_ae f] with q hq
      change S g q = (-1) * conj (S f (-q))
      unfold S
      rw [show g.1.2 q = conj (f.1.2 (-q)) from hq, saddleContourDeriv_conj,
        kapaevSaddleHalfPhase_conj h.positiveScale]
      simp only [map_mul, map_neg, conj_conj, neg_mul, one_mul, neg_neg])
    simpa only [neg_one_mul] using hIntegral
  have hR : offContourCauchyIntegral (kapaevPositiveAiryTailMeasure ρ) γR (R g) z =
      -conj (offContourCauchyIntegral (kapaevPositiveAiryTailMeasure ρ) γR (R f) (conj z)) := by
    have hIntegral := offContourCauchyIntegral_reflect (e := MeasurableEquiv.refl ℝ)
      (MeasurePreserving.id (kapaevPositiveAiryTailMeasure ρ)) (γ := γR) (γ' := γR)
      (f := R f) (f' := R g) (z := z) (c := -1) (fun s => by
        change kapaevPositiveAiryTailPoint a ρ s = conj (kapaevPositiveAiryTailPoint a ρ s)
        exact (conj_ofReal _).symm) (by
      filter_upwards [kapaevFiveComponentReflectedDensity_positive_ae f,
        ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := (0 : ℝ)) (b := 3 - ρ))]
        with s hRefl hs
      change R g s = (-1) * conj (R f s)
      unfold R
      rw [show g.2 s = -conj (f.2 s) from hRefl]
      simp only [map_mul, conj_ofReal, kapaevPositiveAiryTailHalfPhase_conj h hs, mul_neg,
        neg_one_mul])
    simpa only [neg_one_mul] using hIntegral
  let F (d : KapaevFiveComponentDensity ρ) (w : ℂ) :=
    offContourCauchyIntegral angularMeasure γC (C d) w +
      cauchyFactor⁻¹ * (offContourCauchyIntegral rayMeasure γP (P d) w +
        offContourCauchyIntegral rayMeasure γM (M d) w + offContourCauchyIntegral volume γS (S d) w) +
      cauchyFactor⁻¹ * offContourCauchyIntegral (kapaevPositiveAiryTailMeasure ρ) γR (R d) w
  change F g z = conj (F f (conj z))
  unfold F
  rw [hC, hP, hM, hS, hR]
  simp only [map_add, map_mul, conj_cauchyFactor_inv]
  ring

end WP.Analysis.PainleveKapaevSaddleActual
