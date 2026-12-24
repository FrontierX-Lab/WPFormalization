import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedContourPhysicalLocation
import Papers.WP.Proof.Analysis.Painleve.GIKM.AnalyticContourExtension

/-! The actual divided Lax correction minus the additive Cauchy integral
extends through the original contour away from its finite junctions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Metric Set PainleveKapaevActual
open scoped Topology

/-- The closed original supports corresponding to the five oriented integrals. -/
def actualDividedComponentSupport (a ρ : ℝ) : Fin 5 → Set ℂ :=
  ![range (saddleContour a), actualDividedPositiveSegmentSupport a ρ,
    sphere (-2 * (a : ℂ)) (a * ρ), actualDividedExteriorSupport a ρ true,
    actualDividedExteriorSupport a ρ false]

/-- The actual scalar Cauchy terms with the original five physical orientations. -/
def actualDividedCauchyComponent (a ρ : ℝ) (x : ℂ) (i j : Fin 2) : Fin 5 → ℂ → ℂ :=
  ![actualDividedSaddleCauchy a x i j, actualDividedPositiveSegmentCauchy a ρ x i j,
    actualDividedCircleCauchy a ρ x i j, actualDividedExteriorCauchy a ρ x true i j,
    actualDividedExteriorCauchy a ρ x false i j]

/-- The exact additive Cauchy reconstruction from the original divided jump. -/
def actualDividedCauchySum (a ρ : ℝ) (x : ℂ) (i j : Fin 2) (z : ℂ) : ℂ :=
  ∑ k, actualDividedCauchyComponent a ρ x i j k z

private theorem actualDividedCauchyComponent_analyticOff {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (i j : Fin 2) (k : Fin 5) :
    AnalyticOnNhd ℂ (actualDividedCauchyComponent a ρ x i j k)
      (actualDividedComponentSupport a ρ k)ᶜ := by
  fin_cases k
  · exact actualDividedSaddleCauchy_analyticOff h.positiveScale hx hZero i j
  · exact actualDividedPositiveSegmentCauchy_analyticOff h hx i j
  · exact actualDividedCircleCauchy_analyticOff h hx i j
  · exact actualDividedExteriorCauchy_analyticOff h hx hZero true i j
  · exact actualDividedExteriorCauchy_analyticOff h hx hZero false i j

private theorem norm_around_circle_ne_of_mem_off {a ρ : ℝ} {z : ℂ}
    (hz : z ∈ actualDividedOffSupport a ρ) : ‖z + 2 * (a : ℂ)‖ ≠ a * ρ := by
  intro he
  apply actualDividedOffSupport_off_circle hz
  rw [mem_sphere, dist_eq_norm, show z - (-2 * (a : ℂ)) = z + 2 * (a : ℂ) by ring, he]

private theorem add_other_analytic_components {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (i j : Fin 2) {p : ℂ}
    (hp : p ∉ actualDividedJunctions a ρ)
    (k : Fin 5) (hS : p ∈ actualDividedComponentSupport a ρ k)
    {A : ℂ → ℂ} (hA : AnalyticAt ℂ A p)
    (hE : ∀ᶠ z in 𝓝 p, z ∈ actualDividedOffSupport a ρ →
      A z = actualKapaevDeformedCorrection a ρ x z i j - actualDividedCauchyComponent a ρ x i j k z) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E p ∧ ∀ᶠ z in 𝓝 p, z ∈ actualDividedOffSupport a ρ →
      E z = actualKapaevDeformedCorrection a ρ x z i j - actualDividedCauchySum a ρ x i j z := by
  classical
  let B (z : ℂ) := ∑ l ∈ Finset.univ.erase k, actualDividedCauchyComponent a ρ x i j l z
  have hB : AnalyticAt ℂ B p := by
    apply Finset.analyticAt_fun_sum
    intro l hl
    have hkl : k ≠ l := (Finset.mem_erase.mp hl).1.symm
    exact actualDividedCauchyComponent_analyticOff h hx hZero i j l p
      (actualDividedContour_support_pairwise_off_junction h hp hkl hS)
  refine ⟨fun z => A z - B z, hA.sub hB, ?_⟩
  filter_upwards [hE] with z hz hzU
  have hAdd : B z + actualDividedCauchyComponent a ρ x i j k z =
      actualDividedCauchySum a ρ x i j z :=
    Finset.sum_erase_add _ _ (Finset.mem_univ k)
  rw [hz hzU, ← hAdd, add_comm (B z), sub_add_eq_sub_sub]

private theorem actual_divided_exterior_germ_on_offSupport {a ρ t : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (ht : a * ρ / 2 < t)
    (upper : Bool) (i j : Fin 2) :
    let p := actualExteriorHolomorphicChart a upper (t : ℂ)
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E p ∧ ∀ᶠ z in 𝓝 p, z ∈ actualDividedOffSupport a ρ →
      E z = actualKapaevDeformedCorrection a ρ x z i j - actualDividedExteriorCauchy a ρ x upper i j z := by
  dsimp only
  let p := actualExteriorHolomorphicChart a upper (t : ℂ)
  let ψ := actualExteriorHolomorphicInverse a upper
  obtain ⟨E, hE, he⟩ := actual_divided_exterior_ambient_subtraction_germ h hx hZero ht upper i j
  have hp : ψ p = (t : ℂ) := actualExteriorHolomorphicInverse_chart a upper _
  have hRe : a * ρ / 2 < (ψ p).re := by rw [hp, ofReal_re]; exact ht
  have hC : ContinuousAt (fun z => (ψ z).re) p :=
    continuous_re.continuousAt.comp (actualExteriorHolomorphicInverse_analytic a upper p).continuousAt
  refine ⟨E, hE, ?_⟩
  filter_upwards [he, hC.eventually_const_lt hRe] with z hz hZ hOff
  have hN : (ψ z).im ≠ 0 := fun hi =>
    actualDividedOffSupport_off_exterior hOff upper ⟨hi, hZ.le⟩
  exact (hz hN).symm

/-- The original correction minus all five full Cauchy terms is holomorphic
through every original contour point except the five finite junctions. -/
theorem exists_actualDividedCauchyRemainder_analyticOffJunctions {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 x = 1) (i j : Fin 2) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (actualDividedJunctions a ρ)ᶜ ∧
      EqOn F (fun z => actualKapaevDeformedCorrection a ρ x z i j -
        actualDividedCauchySum a ρ x i j z)
        ((actualDividedJunctions a ρ)ᶜ ∩ actualDividedOffSupport a ρ) := by
  apply exists_analyticOnNhd_eqOn_of_dense_germs (dense_actualDividedOffSupport h.positiveScale)
    (finite_actualDividedJunctions a ρ).isClosed.isOpen_compl
  intro p hp
  have hpJ : p ∉ actualDividedJunctions a ρ := hp
  by_cases hS : p ∈ range (saddleContour a)
  · obtain ⟨q, rfl⟩ := hS
    have hq : q ≠ 0 := by
      rintro rfl
      apply hpJ
      simp [actualDividedJunctions, saddleContour_zero]
    obtain ⟨A, hA, hE⟩ := actual_divided_saddle_ambient_subtraction_germ h hx hZero hq i j
    exact add_other_analytic_components h hx hZero i j hpJ 0 ⟨q, rfl⟩ hA
      (hE.mono fun _ hz hU => (hz (actualDividedOffSupport_off_saddle hU)).symm)
  by_cases hP : p ∈ actualDividedPositiveSegmentSupport a ρ
  · obtain ⟨t, ht, rfl⟩ := hP
    have hL : a * ρ - 2 * a < t := lt_of_le_of_ne ht.1 (by
      intro he
      apply hpJ
      simp [actualDividedJunctions, ← he])
    have hR : t < a := lt_of_le_of_ne ht.2 (by
      intro he
      apply hpJ
      simp [actualDividedJunctions, he])
    obtain ⟨A, hA, hE⟩ := actual_divided_positive_segment_ambient_subtraction_germ h hx hL hR i j
    exact add_other_analytic_components h hx hZero i j hpJ 1 ⟨t, ht, rfl⟩ hA
      (hE.mono fun _ hz hU => (hz (actualDividedOffSupport_off_real hU)).symm)
  by_cases hC : p ∈ sphere (-2 * (a : ℂ)) (a * ρ)
  · obtain ⟨hSlit, k, hk⟩ := actualDividedCircle_slit_and_cone_off_junction h hC hpJ
    have hN : ‖p + 2 * (a : ℂ)‖ = a * ρ := by
      rw [mem_sphere, dist_eq_norm, show p - (-2 * (a : ℂ)) = p + 2 * (a : ℂ) by ring] at hC
      exact hC
    obtain ⟨A, hA, hE⟩ := actual_divided_circle_ambient_subtraction_germ h hx hZero hN hSlit k hk i j
    exact add_other_analytic_components h hx hZero i j hpJ 2 hC hA
      (hE.mono fun _ hz hU => (hz (norm_around_circle_ne_of_mem_off hU)).symm)
  have hExterior (upper : Bool) (hE : p ∈ actualDividedExteriorSupport a ρ upper) :
      ∃ E : ℂ → ℂ, AnalyticAt ℂ E p ∧ ∀ᶠ z in 𝓝 p, z ∈ actualDividedOffSupport a ρ →
        E z = actualKapaevDeformedCorrection a ρ x z i j - actualDividedCauchySum a ρ x i j z := by
    rw [actualDividedExteriorSupport_eq_image] at hE
    obtain ⟨t, ht, rfl⟩ := hE
    have ht' : a * ρ / 2 < t := lt_of_le_of_ne ht (by
      intro he
      apply hpJ
      cases upper <;> simp [actualDividedJunctions, ← he])
    obtain ⟨A, hA, hL⟩ := actual_divided_exterior_germ_on_offSupport h hx hZero ht' upper i j
    have hE : actualExteriorHolomorphicChart a upper (t : ℂ) ∈
        actualDividedExteriorSupport a ρ upper := by
      rw [actualDividedExteriorSupport_eq_image]
      exact ⟨t, ht, rfl⟩
    cases upper
    · exact add_other_analytic_components h hx hZero i j hpJ 4 hE hA hL
    · exact add_other_analytic_components h hx hZero i j hpJ 3 hE hA hL
  by_cases hE : p ∈ actualDividedExteriorSupport a ρ true
  · exact hExterior true hE
  by_cases hF : p ∈ actualDividedExteriorSupport a ρ false
  · exact hExterior false hF
  have hSum : AnalyticAt ℂ (actualDividedCauchySum a ρ x i j) p := by
    apply Finset.analyticAt_fun_sum
    intro k _
    apply actualDividedCauchyComponent_analyticOff h hx hZero
    fin_cases k
    · exact hS
    · exact hP
    · exact hC
    · exact hE
    · exact hF
  have hRad : ‖p + 2 * (a : ℂ)‖ ≠ a * ρ := by
    intro hP
    apply hC
    rw [mem_sphere, dist_eq_norm, show p - (-2 * (a : ℂ)) = p + 2 * (a : ℂ) by ring, hP]
  by_cases hOff : p ∉ kapaevDeformedSpectralContour a
  · have hA := actualKapaevDeformedCorrection_analyticAt h hx hOff hRad
    exact ⟨_, (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hA i) j).sub hSum,
      .of_forall fun _ _ => rfl⟩
  rcases lt_or_gt_of_ne hRad with hInside | hOutside
  · obtain ⟨A, hA, hEq⟩ := actualKapaevDeformedCorrection_extends_inside_circle h hx hZero
    have hc : Continuous (fun z : ℂ => ‖z + 2 * (a : ℂ)‖) :=
      (continuous_id.add continuous_const).norm
    refine ⟨fun z => A z i j - actualDividedCauchySum a ρ x i j z,
      (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (hA p hInside) i) j).sub hSum, ?_⟩
    filter_upwards [hc.continuousAt.eventually_lt_const hInside] with z hz hU
    rw [hEq z hz (actualDividedOffSupport_off_spectral hU)]
  · have hSpec := not_not.mp hOff
    rcases hSpec with ((hS' | hR) | hU) | hL
    · exact (hS hS').elim
    · have hZ : ((p.re : ℝ) : ℂ) = p := Complex.ext (by simp) (by simp [hR.1])
      have hLeft : p.re < a * ρ - 2 * a := by
        by_contra! h
        exact hP ⟨p.re, ⟨h, hR.2⟩, hZ⟩
      have hAbs : a * ρ < |p.re + 2 * a| := by
        have hZ' : p + 2 * (a : ℂ) = ((p.re + 2 * a : ℝ) : ℂ) := calc
          _ = (p.re : ℂ) + 2 * (a : ℂ) := congrArg (· + 2 * (a : ℂ)) hZ.symm
          _ = _ := by rw [ofReal_add, ofReal_mul, ofReal_ofNat]
        rw [hZ', norm_real, Real.norm_eq_abs] at hOutside
        exact hOutside
      have hNeg : p.re + 2 * a < 0 := by
        by_contra! h
        rw [abs_of_nonneg h] at hAbs
        linarith only [hLeft, hAbs]
      rw [abs_of_neg hNeg] at hAbs
      have ht : p.re < -2 * a - a * ρ := by linarith only [hAbs]
      obtain ⟨A, hA, hEq⟩ := exists_actualKapaevDeformedCorrection_negativeCut_germ h hx hZero ht
      rw [hZ] at hA hEq
      refine ⟨fun z => A z i j - actualDividedCauchySum a ρ x i j z,
        (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hA i) j).sub hSum, ?_⟩
      exact hEq.mono fun _ hz hU => by rw [hz (actualDividedOffSupport_off_real hU)]
    · change 0 ≤ p.im ∧ Real.sqrt 3 * (p.re + 2 * a) + p.im = 0 at hU
      exact (hE (actualDividedExteriorSupport_of_shifted_halfLine true (by simpa using hU.1)
        (by simpa using hU.2) hOutside.le)).elim
    · change p.im ≤ 0 ∧ Real.sqrt 3 * (p.re + 2 * a) - p.im = 0 at hL
      exact (hF (actualDividedExteriorSupport_of_shifted_halfLine false (by simpa using hL.1)
        (by simpa [sub_eq_add_neg] using hL.2) hOutside.le)).elim

end WP.Analysis.PainleveKapaevSaddleActual
