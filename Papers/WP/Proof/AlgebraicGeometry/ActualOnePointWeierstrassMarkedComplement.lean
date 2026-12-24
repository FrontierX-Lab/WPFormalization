import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartQuotient

/-! The original affine `Z` chart is the actual complement of the infinity section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type*) [CommRing R] (A B : R)

private theorem markedChart_eval_coordinate (i : Fin 3) :
    markChartEvaluation R A B (chartCoordinate R A B 1 i) = ![0, 1, 0] i := by
  rw [chartCoordinate, markChartEvaluation_fraction, markHomogeneousEvaluation_variable]

private lemma markedChart_prime_x_of_z (p : PrimeSpectrum (chartRing R A B 1))
    (hz : chartCoordinate R A B 1 2 ∈ p.asIdeal) : chartCoordinate R A B 1 0 ∈ p.asIdeal := by
  let x := chartCoordinate R A B 1 0
  let z := chartCoordinate R A B 1 2
  have hEq := chartEval_equation R A B 1
  simp only [equation, map_sub, map_mul, map_pow, chartEval_C, chartEval_X, chartCoordinate_self,
    one_pow, one_mul] at hEq
  have hCube : x ^ 3 = z - chartGround R A B 1 A * x * z ^ 2 - chartGround R A B 1 B * z ^ 3 := by
    change z - x ^ 3 - chartGround R A B 1 A * x * z ^ 2 - chartGround R A B 1 B * z ^ 3 = 0 at hEq
    linear_combination -hEq
  have h₂ : z ^ 2 ∈ p.asIdeal := by rw [pow_two]; exact p.asIdeal.mul_mem_left _ hz
  have h₃ : z ^ 3 ∈ p.asIdeal := by
    have hPow : z ^ (3 : ℕ) = z ^ 2 * z := pow_succ z 2
    rw [hPow]
    exact p.asIdeal.mul_mem_left _ hz
  have hp : x ^ 3 ∈ p.asIdeal := by
    rw [hCube]
    exact p.asIdeal.sub_mem (p.asIdeal.sub_mem hz (p.asIdeal.mul_mem_left _ h₂))
      (p.asIdeal.mul_mem_left _ h₃)
  rw [show x ^ 3 = (x * x) * x by ring] at hp
  rcases p.isPrime.mem_or_mem hp with h | h
  · exact (p.isPrime.mem_or_mem h).elim id id
  · exact h

private theorem markedChart_prime_eq_mark (p : PrimeSpectrum (chartRing R A B 1))
    (hz : chartCoordinate R A B 1 2 ∈ p.asIdeal) :
    PrimeSpectrum.comap (markChartEvaluation R A B)
      (PrimeSpectrum.comap (chartGround R A B 1) p) = p := by
  let q := Ideal.Quotient.mk p.asIdeal
  let f := (q.comp (chartGround R A B 1)).comp (markChartEvaluation R A B)
  have h : (f.comp (chartEval R A B 1)) = q.comp (chartEval R A B 1) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [f, RingHom.comp_apply, chartEval_C, markChartEvaluation_ground]
    · intro i
      simp only [f, RingHom.comp_apply, chartEval_X, markedChart_eval_coordinate]
      fin_cases i
      · simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr (markedChart_prime_x_of_z R A B p hz)).symm
      · simp
      · simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hz).symm
  have hAll : f = q := by
    apply RingHom.ext
    intro a
    obtain ⟨b, rfl⟩ := chartEval_surjective R A B 1 a
    exact RingHom.congr_fun h b
  apply PrimeSpectrum.ext
  ext a
  change chartGround R A B 1 (markChartEvaluation R A B a) ∈ p.asIdeal ↔ a ∈ p.asIdeal
  simp only [← Ideal.Quotient.eq_zero_iff_mem]
  change f a = 0 ↔ q a = 0
  rw [hAll]

/-- In the actual marked affine chart, the image of the original section
is exactly the zero set of the coordinate `Z/Y`. -/
theorem markedChart_range : Set.range (Spec.map (CommRingCat.ofHom (markChartEvaluation R A B))) =
    {p : Spec (CommRingCat.of (chartRing R A B 1)) |
      p ∉ PrimeSpectrum.basicOpen (chartCoordinate R A B 1 2)} := by
  ext p
  change (∃ x, PrimeSpectrum.comap (markChartEvaluation R A B) x = p) ↔
    ¬ p ∈ PrimeSpectrum.basicOpen (chartCoordinate R A B 1 2)
  rw [PrimeSpectrum.mem_basicOpen, Classical.not_not]
  constructor
  · rintro ⟨x, rfl⟩
    change markChartEvaluation R A B (chartCoordinate R A B 1 2) ∈ x.asIdeal
    rw [markedChart_eval_coordinate]
    change (0 : R) ∈ x.asIdeal
    exact x.asIdeal.zero_mem
  · intro hp
    exact ⟨PrimeSpectrum.comap (chartGround R A B 1) p, markedChart_prime_eq_mark R A B p hp⟩

private theorem preimage_affine_in_markedChart :
    intoCurve R A B 1 ⁻¹ᵁ chartOpen R A B 2 =
      PrimeSpectrum.basicOpen (chartCoordinate R A B 1 2) := by
  simpa only [intoCurve, chartOpen, chartCoordinate,
    HomogeneousLocalization.Away.isLocalizationElem, pow_one] using
      Proj.awayι_preimage_basicOpen (𝒜 := grading R A B)
        (variableClass_degree_one R A B 1) Nat.zero_lt_one
        (variableClass_degree_one R A B 2) Nat.zero_lt_one

/-- The original affine cubic is the open complement of the original marked section. -/
theorem range_mark_eq_complement_affineChart : Set.range (mark R A B) =
    (chartOpen R A B 2 : Set (projectiveCurve R A B))ᶜ := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩ hp
    let a := Spec.map (CommRingCat.ofHom (markChartEvaluation R A B)) p
    have ha : a ∈ intoCurve R A B 1 ⁻¹ᵁ chartOpen R A B 2 := hp
    rw [preimage_affine_in_markedChart] at ha
    have hMark : a ∈ Set.range (Spec.map (CommRingCat.ofHom (markChartEvaluation R A B))) :=
      ⟨p, rfl⟩
    rw [markedChart_range] at hMark
    exact hMark ha
  · intro hx
    have hY : x ∈ chartOpen R A B 1 := by
      have h : x ∈ (⊤ : (projectiveCurve R A B).Opens) := trivial
      rw [← markAndAffineCharts_cover R A B] at h
      exact (show x ∈ chartOpen R A B 1 ∨ x ∈ chartOpen R A B 2 from h).resolve_right hx
    let : IsOpenImmersion (intoCurve R A B 1) := by
      unfold intoCurve
      infer_instance
    have hRange : (intoCurve R A B 1).opensRange = chartOpen R A B 1 :=
      Proj.opensRange_awayι (grading R A B) (variableClass R A B 1)
        (variableClass_degree_one R A B 1) Nat.zero_lt_one
    have hy : x ∈ (intoCurve R A B 1).opensRange := by
      rw [hRange]
      exact hY
    obtain ⟨a, rfl⟩ := hy
    have ha : a ∉ intoCurve R A B 1 ⁻¹ᵁ chartOpen R A B 2 := hx
    rw [preimage_affine_in_markedChart] at ha
    have hm : a ∈ Set.range (Spec.map (CommRingCat.ofHom (markChartEvaluation R A B))) := by
      rw [markedChart_range]
      exact ha
    obtain ⟨p, rfl⟩ := hm
    exact ⟨p, rfl⟩

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
