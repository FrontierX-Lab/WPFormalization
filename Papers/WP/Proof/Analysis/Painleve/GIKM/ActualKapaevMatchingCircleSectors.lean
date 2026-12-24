import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevCircleExteriorFullL2
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevUniformAiryMatching
import Mathlib.Algebra.Polynomial.Roots

/-! The actual angular matching-circle parameter avoids the sector boundaries almost everywhere. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle ActualAiry MeasureTheory Set Filter Polynomial
open scoped ComplexConjugate

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := haarAddCircle
private instance : NullSingletonClass angularMeasure :=
  ⟨kapaev_matching_circle_angular_singleton_null⟩

/-- The original shifted physical circle in its normalized angular parameter. -/
def kapaevMatchingCircleDisplacement (R : ℝ) (θ : AddCircle (1 : ℝ)) : ℂ :=
  (R : ℂ) * fourier 1 θ

/-- Each original circle displacement has exactly the matching radius. -/
theorem norm_kapaevMatchingCircleDisplacement {R : ℝ} (hR : 0 ≤ R) (θ : AddCircle (1 : ℝ)) :
    ‖kapaevMatchingCircleDisplacement R θ‖ = R := by
  rw [kapaevMatchingCircleDisplacement, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hR,
    fourier_apply, Circle.norm_coe, mul_one]

private lemma kapaevMatchingCircleDisplacement_injective {R : ℝ} (hR : 0 < R) :
    Function.Injective (kapaevMatchingCircleDisplacement R) := by
  let C := AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num : (1 : ℝ) ≠ 0)
  intro θ ξ h
  have hDir : fourier 1 θ = fourier 1 ξ :=
    mul_left_cancel₀ (ofReal_ne_zero.mpr hR.ne') h
  apply C.injective
  apply Subtype.ext
  simpa only [C, AddCircle.homeomorphCircle_apply, ← fourier_one] using hDir

private lemma airyRayPoint_cube_im_zero (j : Fin 4) (r : ℝ) : ((airyRayPoint j r) ^ 3).im = 0 := by
  have hω : (airyOmega ^ 2) ^ 3 = 1 := by rw [← pow_mul, show 2 * 3 = 3 * 2 by norm_num,
    pow_mul, airyOmega_cube, one_pow]
  fin_cases j <;> simp [airyRayPoint, mul_pow, hω, airyOmega_cube, ← ofReal_neg, ← ofReal_pow]

private def kapaevCircleSectorPolynomial (a R : ℝ) : ℂ[X] :=
  let T : ℂ[X] := Polynomial.X
  T ^ 10 - Polynomial.C ((10 * a : ℝ) : ℂ) * T ^ 9 +
    Polynomial.C ((25 * a ^ 2 : ℝ) : ℂ) * T ^ 8 -
    (Polynomial.C ((25 * a ^ 2 * R ^ 6 : ℝ) : ℂ) * T ^ 2 -
      Polynomial.C ((10 * a * R ^ 8 : ℝ) : ℂ) * T + Polynomial.C ((R ^ 10 : ℝ) : ℂ))

private lemma kapaevCircleSectorPolynomial_ne_zero (a R : ℝ) :
    kapaevCircleSectorPolynomial a R ≠ 0 := by
  intro h
  have h10 := congrArg (fun p : ℂ[X] => p.coeff 10) h
  simp only [kapaevCircleSectorPolynomial, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow,
    coeff_X, coeff_C] at h10
  norm_num at h10

private lemma kapaevCircleSectorPolynomial_eval_zero {a R : ℝ} {u : ℂ} (hU : ‖u‖ = R)
    (hReal : (u ^ 3 * (5 * (a : ℂ) - u) ^ 2).im = 0) :
    (kapaevCircleSectorPolynomial a R).eval u = 0 := by
  have hConj : u ^ 3 * (5 * (a : ℂ) - u) ^ 2 = conj (u ^ 3 * (5 * (a : ℂ) - u) ^ 2) := by
    apply Complex.ext
    · exact (Complex.conj_re _).symm
    · rw [Complex.conj_im, hReal, neg_zero]
  have hMul : u * conj u = ((R ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', hU, ofReal_pow]
  have hP : (kapaevCircleSectorPolynomial a R).eval u =
      u ^ 8 * (5 * (a : ℂ) - u) ^ 2 - (R : ℂ) ^ 6 * (5 * (a : ℂ) * u - (R : ℂ) ^ 2) ^ 2 := by
    simp only [kapaevCircleSectorPolynomial, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    push_cast
    ring
  have hShift : u * (5 * (a : ℂ) - conj u) = 5 * (a : ℂ) * u - (R : ℂ) ^ 2 := by
    rw [mul_sub, hMul, ofReal_pow]
    ring
  have hR6 : (R : ℂ) ^ 6 = (u * conj u) ^ 3 := by
    rw [hMul, ofReal_pow, ← pow_mul]
  rw [hP, ← hShift, hR6]
  calc
    _ = u ^ 5 * (u ^ 3 * (5 * (a : ℂ) - u) ^ 2 - (conj u) ^ 3 * (5 * (a : ℂ) - conj u) ^ 2) := by
      ring
    _ = _ := by
      simp only [map_mul, map_pow, map_sub, conj_ofReal, map_ofNat] at hConj
      rw [hConj, sub_self, mul_zero]

private lemma kapaevCircleSectorPolynomial_eval_zero_of_airyContour {a R : ℝ} {u : ℂ} (ha : 0 < a)
    (hU : ‖u‖ = R) (hRay : kapaevAiryCoordinate a u ∈ normalizedAiryContour) :
    (kapaevCircleSectorPolynomial a R).eval u = 0 := by
  obtain ⟨j, r, _, h⟩ := hRay
  have hIm := airyRayPoint_cube_im_zero j r
  rw [h, kapaevAiryCoordinate_cubed ha, mul_im] at hIm
  apply kapaevCircleSectorPolynomial_eval_zero hU
  norm_num [div_re, div_im] at hIm
  rw [mul_im]
  linarith only [hIm]

/-- The original matching circle lies in the physical Airy matching sectors almost everywhere. -/
theorem ae_kapaevMatchingCircleDisplacement_sector {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ∀ᵐ θ ∂angularMeasure, kapaevMatchingCircleDisplacement R θ ∈ slitPlane ∧
      kapaevAiryCoordinate a (kapaevMatchingCircleDisplacement R θ) ∈ normalizedAiryDomain := by
  classical
  let P := kapaevCircleSectorPolynomial a R
  let F : Set ℂ := (P.roots.toFinset : Set ℂ)
  have hF : F.Finite := Finset.finite_toSet _
  have hp : P ≠ 0 := kapaevCircleSectorPolynomial_ne_zero a R
  let T := (kapaevMatchingCircleDisplacement R) ⁻¹' F
  have hT : T.Finite := hF.preimage (kapaevMatchingCircleDisplacement_injective hR).injOn
  have hμ : angularMeasure T = 0 := hT.measure_zero _
  have hAE : ∀ᵐ θ ∂angularMeasure, θ ∉ T := by
    change Tᶜ ∈ ae angularMeasure
    rw [mem_ae_iff, compl_compl, hμ]
  filter_upwards [hAE] with θ hθ
  let u := kapaevMatchingCircleDisplacement R θ
  have hU : ‖u‖ = R := norm_kapaevMatchingCircleDisplacement hR.le θ
  have hNot : P.eval u ≠ 0 := by
    intro he
    exact hθ (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he))
  constructor
  · by_contra h
    have hIm : u.im = 0 := by
      by_contra hi
      exact h (Or.inr hi)
    have he : ((u ^ 3) * (5 * (a : ℂ) - u) ^ 2).im = 0 := by
      have hu : u = (u.re : ℂ) := Complex.ext (by simp) (by simpa using hIm)
      have hFive : (5 : ℂ) * (a : ℂ) = ((5 * a : ℝ) : ℂ) := by push_cast; rfl
      rw [hu, hFive, ← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_im]
    exact hNot (kapaevCircleSectorPolynomial_eval_zero hU he)
  · intro h
    exact hNot (kapaevCircleSectorPolynomial_eval_zero_of_airyContour ha hU h)

private lemma norm_airyRayPoint' (j : Fin 4) {r : ℝ} (hr : 0 ≤ r) :
    ‖airyRayPoint j r‖ = r := by
  fin_cases j <;> simp [airyRayPoint, norm_mul, norm_pow, airyOmega_norm,
    Real.norm_eq_abs, abs_of_nonneg hr]

/-- The matching circle meets the four straight physical rays in an angular null set. -/
theorem ae_kapaevMatchingCircleDisplacement_straight_sector {R : ℝ} (hR : 0 < R) :
    ∀ᵐ θ ∂angularMeasure, kapaevMatchingCircleDisplacement R θ ∈ normalizedAiryDomain := by
  let F : Set ℂ := range (fun j : Fin 4 => airyRayPoint j R)
  have hF : F.Finite := finite_range _
  let E := kapaevMatchingCircleDisplacement R ⁻¹' F
  have hE : E.Finite := hF.preimage (kapaevMatchingCircleDisplacement_injective hR).injOn
  have hAE : ∀ᵐ θ ∂angularMeasure, θ ∉ E := by
    change Eᶜ ∈ ae angularMeasure
    rw [mem_ae_iff, compl_compl, hE.measure_zero _]
  filter_upwards [hAE] with θ hθ
  rintro ⟨j, r, hr, he⟩
  have hRadius := congrArg norm he
  rw [norm_airyRayPoint' j hr, norm_kapaevMatchingCircleDisplacement hR.le θ] at hRadius
  exact hθ ⟨j, by simpa only [hRadius] using he⟩

/-- The original circle meets the real axis and two full exterior supporting lines only on a null set. -/
theorem ae_kapaevMatchingCircleDisplacement_off_supportingLines {R : ℝ} (hR : 0 < R) :
    ∀ᵐ θ ∂angularMeasure,
      let u := kapaevMatchingCircleDisplacement R θ
      u.im ≠ 0 ∧ Real.sqrt 3 * u.re + u.im ≠ 0 ∧ Real.sqrt 3 * u.re - u.im ≠ 0 := by
  let P : ℂ[X] := Polynomial.X ^ 6 - Polynomial.C ((R : ℂ) ^ 6)
  have hP : P ≠ 0 := by
    intro h
    have hh := congrArg (fun p : ℂ[X] => p.coeff 6) h
    simp only [P, coeff_sub, coeff_X_pow, coeff_C, coeff_zero] at hh
    norm_num at hh
  let F : Set ℂ := {u | IsRoot P u}
  have hF : F.Finite := Polynomial.finite_setOfPred_isRoot hP
  have hE : ((kapaevMatchingCircleDisplacement R) ⁻¹' F).Finite :=
    hF.preimage (kapaevMatchingCircleDisplacement_injective hR).injOn
  filter_upwards [hE.countable.ae_notMem angularMeasure] with θ hθ
  dsimp only
  let u := kapaevMatchingCircleDisplacement R θ
  suffices hCube : (u ^ 3).im ≠ 0 by
    have hh : (u ^ 3).im = u.im * (3 * u.re ^ 2 - u.im ^ 2) := by
      simp only [pow_succ, pow_zero, one_mul, mul_re, mul_im]
      ring
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hOther (h : u.im = Real.sqrt 3 * u.re ∨ u.im = -(Real.sqrt 3 * u.re)) : False := by
      apply hCube
      rw [hh, show u.im ^ 2 = 3 * u.re ^ 2 by
        rcases h with h | h <;> rw [h] <;> simp [mul_pow, hs], sub_self, mul_zero]
    exact ⟨fun h => hCube (by rw [hh, h, zero_mul]),
      fun h => hOther (Or.inr (by linarith only [h])),
      fun h => hOther (Or.inl (by linarith only [h]))⟩
  intro hCube
  apply hθ
  change IsRoot P u
  have hReal : conj (u ^ 3) = u ^ 3 := by
    apply Complex.ext
    · exact Complex.conj_re _
    · rw [Complex.conj_im, hCube, neg_zero]
  have hN := norm_kapaevMatchingCircleDisplacement hR.le θ
  change ‖u‖ = R at hN
  have hPower : u ^ 6 = (R : ℂ) ^ 6 := calc
    _ = u ^ 3 * u ^ 3 := by ring
    _ = u ^ 3 * conj (u ^ 3) := by rw [hReal]
    _ = (u * conj u) ^ 3 := by rw [map_pow, mul_pow]
    _ = _ := by rw [Complex.mul_conj', hN]; ring
  simp only [IsRoot, P, eval_sub, eval_pow, eval_X, eval_C, hPower, sub_self]

end WP.Analysis.PainleveKapaevSaddleActual
