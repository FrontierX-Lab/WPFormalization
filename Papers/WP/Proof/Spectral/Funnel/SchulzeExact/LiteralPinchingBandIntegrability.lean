import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingCommutatorKernel

/-! The products in the physical integration by parts are integrable on
the whole period cell because the actual derivative is supported in its
compact band and the original separated Green rows are bounded there. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter

namespace WP.V5.Spectral.SchulzeExact

/-- The hypotheses of the literal radial integration by parts follow
from one physical separated row bound and an original smooth band test. -/
theorem literal_pinching_band_product_integrable
    (z : ℂ) (ell A A₁ B b v : ℝ) (hz : 1/2 < z.re) (he : 0 ≤ ell)
    (hA : 0 < A) (hAA : A ≤ A₁) (hBA : B < A) (hb : b ≤ B) (hb₁ : ell = 0 → b ≤ 1)
    (hSep : (if ell = 0 then max (2*b) 0 else max b 0) < A)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 1 β) (hSupp : tsupport β ⊆ Icc A A₁)
    (u : ℝ × ℝ → ℂ) (hu : ContDiff ℝ 1 u) (M : ℝ)
    (hBound : ∀ a ∈ Icc A A₁, ∀ t : ℝ,
      ‖pinchingSeparatedGreenRow z ell a b (t-v)‖ +
        ‖pinchingSeparatedNormalRow z ell a b (t-v)‖ ≤ M) :
    let K (a t : ℝ) := pinchingSeparatedGreenRow z ell a b (t-v)
    Integrable (fun p : ℝ × ℝ => K p.1 p.2 *
      physicalRadialCutoffDifferential β (fun a => u (a,p.2)) p.1) literalPinchingFullArea ∧
    Integrable (fun p : ℝ × ℝ =>
      physicalRadialCutoffDifferential β (fun a => K a p.2) p.1 * u p) literalPinchingFullArea := by
  intro K
  let μ := literalPinchingFullArea
  let ν := literalPinchingBandArea A A₁
  let S := Icc A A₁ ×ˢ (univ : Set ℝ)
  let T := Icc A A₁ ×ˢ Ico (0 : ℝ) 1
  let C := Icc A A₁ ×ˢ Icc (0 : ℝ) 1
  have hS : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hT : MeasurableSet T := measurableSet_Icc.prod measurableSet_Ico
  have hν : μ.restrict S = ν := by
    unfold μ S literalPinchingFullArea ν literalPinchingBandArea
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  have hν' : ν = (volume : Measure (ℝ × ℝ)).restrict T := by
    unfold ν T literalPinchingBandArea
    rw [Measure.prod_restrict]
    rfl
  letI : IsFiniteMeasure ν := by unfold ν literalPinchingBandArea; infer_instance
  let G (p : ℝ × ℝ) := (literalPinchingBandRows z ell A A₁ B ((b,v),p)).1
  let D (p : ℝ × ℝ) := (literalPinchingBandRows z ell A A₁ B ((b,v),p)).2
  have hRows := (measurable_literal_pinching_band_rows z ell A A₁ B hz he hA hAA hBA).comp
    ((measurable_const : Measurable (fun _ : ℝ × ℝ => (b,v))).prodMk measurable_id)
  have hG : Measurable G := measurable_fst.comp hRows
  have hD : Measurable D := measurable_snd.comp hRows
  let e : ℝ × ℝ := (1,0)
  let U (p : ℝ × ℝ) := fderiv ℝ u p e
  have hU : Continuous U := (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hRad (p : ℝ × ℝ) : deriv (fun a => u (a,p.2)) p.1 = U p :=
    ((hu.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  let c (p : ℝ × ℝ) : ℂ := ((deriv β p.1 : ℝ) : ℂ)
  let d (p : ℝ × ℝ) : ℂ := 2*(β p.1 : ℂ)
  have hc : Continuous c := Complex.continuous_ofReal.comp
    ((hβ.continuous_deriv (by norm_num)).comp continuous_fst)
  have hd : Continuous d := continuous_const.mul (Complex.continuous_ofReal.comp
    (hβ.continuous.comp continuous_fst))
  let F (p : ℝ × ℝ) := G p*(c p*u p+d p*U p)
  let E (p : ℝ × ℝ) := (c p*G p+d p*D p)*u p
  have hF : Measurable F := hG.mul ((hc.measurable.mul hu.continuous.measurable).add
    (hd.measurable.mul hU.measurable))
  have hE : Measurable E := ((hc.measurable.mul hG).add (hd.measurable.mul hD)).mul hu.continuous.measurable
  obtain ⟨N,hN⟩ : BddAbove ((fun p : ℝ × ℝ => ‖c p‖+‖d p‖+‖u p‖+‖U p‖) '' C) :=
    (isCompact_Icc.prod isCompact_Icc).bddAbove_image
      (((hc.norm.add hd.norm).add hu.continuous.norm).add hU.norm).continuousOn
  let L := max 0 N
  have hL : 0 ≤ L := le_max_left _ _
  have hBds (p : ℝ × ℝ) (hp : p ∈ T) : ‖c p‖ ≤ L ∧ ‖d p‖ ≤ L ∧ ‖u p‖ ≤ L ∧ ‖U p‖ ≤ L := by
    have h := (hN (mem_image_of_mem _ (show p ∈ C from ⟨hp.1,hp.2.1,hp.2.2.le⟩))).trans (le_max_right 0 N)
    constructor
    · linarith only [h,norm_nonneg (d p),norm_nonneg (u p),norm_nonneg (U p)]
    constructor
    · linarith only [h,norm_nonneg (c p),norm_nonneg (u p),norm_nonneg (U p)]
    constructor
    · linarith only [h,norm_nonneg (c p),norm_nonneg (d p),norm_nonneg (U p)]
    · linarith only [h,norm_nonneg (c p),norm_nonneg (d p),norm_nonneg (u p)]
  have hGN (p : ℝ × ℝ) (hp : p ∈ T) : ‖G p‖ ≤ max 0 M ∧ ‖D p‖ ≤ max 0 M := by
    have h := hBound p.1 hp.1 p.2
    simp only [G,D,literalPinchingBandRows,ite_eq_left (show p.1 ∈ Icc A A₁ ∧ b ≤ B from ⟨hp.1,hb⟩)]
    exact ⟨((le_add_of_nonneg_right (norm_nonneg _)).trans h).trans (le_max_right _ _),
      ((le_add_of_nonneg_left (norm_nonneg _)).trans h).trans (le_max_right _ _)⟩
  have hFInt : Integrable F ν := Integrable.of_bound hF.aestronglyMeasurable (2*max 0 M*L^2) (by
    rw [hν']
    filter_upwards [ae_restrict_mem hT] with p hp
    have h := hBds p hp
    have hM := hGN p hp
    calc
      ‖F p‖ ≤ ‖G p‖*(‖c p‖*‖u p‖+‖d p‖*‖U p‖) := by
        rw [show F p = G p*(c p*u p+d p*U p) from rfl,norm_mul]
        simpa only [norm_mul] using mul_le_mul_of_nonneg_left (norm_add_le (c p*u p) (d p*U p)) (norm_nonneg (G p))
      _ ≤ max 0 M*(L*L+L*L) := mul_le_mul hM.1
        (add_le_add (mul_le_mul h.1 h.2.2.1 (norm_nonneg _) hL)
          (mul_le_mul h.2.1 h.2.2.2 (norm_nonneg _) hL)) (by positivity) (le_max_left _ _)
      _ = _ := by ring)
  have hEInt : Integrable E ν := Integrable.of_bound hE.aestronglyMeasurable (2*max 0 M*L^2) (by
    rw [hν']
    filter_upwards [ae_restrict_mem hT] with p hp
    have h := hBds p hp
    have hM := hGN p hp
    calc
      ‖E p‖ ≤ (‖c p‖*‖G p‖+‖d p‖*‖D p‖)*‖u p‖ := by
        rw [show E p = (c p*G p+d p*D p)*u p from rfl,norm_mul]
        simpa only [norm_mul] using mul_le_mul_of_nonneg_right (norm_add_le (c p*G p) (d p*D p)) (norm_nonneg (u p))
      _ ≤ (L*max 0 M+L*max 0 M)*L := mul_le_mul
        (add_le_add (mul_le_mul h.1 hM.1 (norm_nonneg _) hL)
          (mul_le_mul h.2.1 hM.2 (norm_nonneg _) hL)) h.2.2.1 (by positivity) (by positivity)
      _ = _ := by ring)
  have hOutside (p : ℝ × ℝ) (hp : p ∉ S) : β p.1 = 0 ∧ deriv β p.1 = 0 := by
    have hn : p.1 ∉ tsupport β := fun h => hp ⟨hSupp h,mem_univ _⟩
    exact ⟨image_eq_zero_of_notMem_tsupport hn,
      image_eq_zero_of_notMem_tsupport (fun h => hn (tsupport_deriv_subset h))⟩
  have hRead (p : ℝ × ℝ) (hp : p ∈ S) :
      deriv (fun a => K a p.2) p.1 = D p := by
    rw [show D p = pinchingSeparatedNormalRow z ell p.1 b (p.2-v) by
      simp only [D,literalPinchingBandRows,ite_eq_left (show p.1 ∈ Icc A A₁ ∧ b ≤ B from ⟨hp.1,hb⟩)]]
    exact ((actual_separated_pinching_radial_C1 z ell b (p.2-v) hz he hb₁).2 p.1
      (hSep.trans_le hp.1.1)).deriv
  refine ⟨?_,?_⟩
  · apply ((integrable_indicator_iff hS).mpr (hν.symm ▸ hFInt)).congr
    apply Eventually.of_forall
    intro p
    by_cases hp : p ∈ S
    · simp only [indicator_of_mem hp,F,G,literalPinchingBandRows,
        ite_eq_left (show p.1 ∈ Icc A A₁ ∧ b ≤ B from ⟨hp.1,hb⟩),K,physicalRadialCutoffDifferential,
        hRad,c,d,mul_assoc]
    · obtain ⟨h0,h0'⟩ := hOutside p hp
      simp only [indicator_of_notMem hp,physicalRadialCutoffDifferential,h0,h0',
        Complex.ofReal_zero,zero_mul,mul_zero,zero_add]
  · apply ((integrable_indicator_iff hS).mpr (hν.symm ▸ hEInt)).congr
    apply Eventually.of_forall
    intro p
    by_cases hp : p ∈ S
    · simp only [indicator_of_mem hp,E,G,literalPinchingBandRows,
        ite_eq_left (show p.1 ∈ Icc A A₁ ∧ b ≤ B from ⟨hp.1,hb⟩),K,physicalRadialCutoffDifferential,
        hRead p hp,c,d,mul_assoc]
    · obtain ⟨h0,h0'⟩ := hOutside p hp
      simp only [indicator_of_notMem hp,physicalRadialCutoffDifferential,h0,h0',
        Complex.ofReal_zero,zero_mul,mul_zero,zero_add]

end WP.V5.Spectral.SchulzeExact
