import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceProj

/-! The coefficients and the opposite-coordinate ratio generate each actual affine Proj chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open HomogeneousLocalization Polynomial
open scoped WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type*} [CommRing B] (u v : B)

local instance coordinatesOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev Q := GradedIncidenceAlgebra u v
local instance coordinatesQuotientCommRing : CommRing (Q u v) := Ideal.Quotient.commRing (gradedIncidenceIdeal u v)

private abbrev variableClass (i : Fin 2) : Q u v := Ideal.Quotient.mk (gradedIncidenceIdeal u v) (MvPolynomial.X i)

private def opposite (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

/-- The original coefficient ring maps into each actual degree-zero localization. -/
def incidenceProjChartCoefficients (i : Fin 2) : A u v →+* IncidenceProjChartRing u v i :=
  (HomogeneousLocalization.fromZeroRingHom (gradedIncidenceGrading u v) _).comp
    (algebraMap (A u v) (gradedIncidenceGrading u v 0))

/-- The fraction of two genuine degree-one incidence coordinates. -/
def incidenceProjChartRatio (i j : Fin 2) : IncidenceProjChartRing u v i :=
  Away.mk (gradedIncidenceGrading u v) (gradedIncidence_variable_degreeOne u v i) 1 (variableClass u v j)
    (by simpa only [one_smul] using gradedIncidence_variable_degreeOne u v j)

/-- The polynomial chart parameter is the actual ratio of the two incidence coordinates. -/
def polynomialToIncidenceProjChart (i : Fin 2) : Polynomial (A u v) →+* IncidenceProjChartRing u v i :=
  Polynomial.eval₂RingHom (incidenceProjChartCoefficients u v i) (incidenceProjChartRatio u v i (opposite i))

private abbrev FullLocalization (i : Fin 2) := Localization.Away (variableClass u v i)
private def chartValue (i : Fin 2) : IncidenceProjChartRing u v i →+* FullLocalization u v i := by
  change HomogeneousLocalization (gradedIncidenceGrading u v) (Submonoid.powers (variableClass u v i)) →+*
    Localization.Away (variableClass u v i)
  exact algebraMap _ _
private def chartInverse (i : Fin 2) : FullLocalization u v i :=
  Localization.mk 1 ⟨variableClass u v i, Submonoid.mem_powers _⟩
private def localVariable (i j : Fin 2) : FullLocalization u v i :=
  algebraMap (Q u v) (FullLocalization u v i) (variableClass u v j)
private def localCoefficients (i : Fin 2) : A u v →+* FullLocalization u v i :=
  (algebraMap (Q u v) (FullLocalization u v i)).comp (algebraMap (A u v) (Q u v))

private theorem chartValue_ratio (i j : Fin 2) :
    chartValue u v i (incidenceProjChartRatio u v i j) = chartInverse u v i * localVariable u v i j := by
  change Localization.mk (variableClass u v j) ⟨variableClass u v i ^ 1, _⟩ =
    Localization.mk 1 ⟨variableClass u v i, _⟩ * Localization.mk (variableClass u v j) 1
  rw [Localization.mk_mul]
  simp

private theorem chartInverse_mul_active (i : Fin 2) : chartInverse u v i * localVariable u v i i = 1 := by
  change Localization.mk 1 ⟨variableClass u v i, _⟩ *
    algebraMap (Q u v) (FullLocalization u v i) (variableClass u v i) = 1
  rw [Localization.mk_eq_mk']
  exact (mul_comm (IsLocalization.mk' (FullLocalization u v i) 1 ⟨variableClass u v i, _⟩) _).trans
    (IsLocalization.Away.mul_invSelf (S := FullLocalization u v i) (variableClass u v i))

private theorem chartValue_coefficients (i : Fin 2) (c : A u v) :
    chartValue u v i (incidenceProjChartCoefficients u v i c) = localCoefficients u v i c := rfl

private theorem localEvaluation (i : Fin 2) (p : GradedIncidenceAmbient u v) :
    p.eval₂ (localCoefficients u v i) (localVariable u v i) =
      algebraMap (Q u v) (FullLocalization u v i) (Ideal.Quotient.mk (gradedIncidenceIdeal u v) p) := by
  have h : MvPolynomial.aeval (variableClass u v) = Ideal.Quotient.mkₐ (A u v) (gradedIncidenceIdeal u v) := by
    apply MvPolynomial.algHom_ext
    intro j
    exact MvPolynomial.aeval_X _ j
  have he := MvPolynomial.eval₂_comp_left (algebraMap (Q u v) (FullLocalization u v i))
    (algebraMap (A u v) (Q u v)) (variableClass u v) p
  change algebraMap (Q u v) (FullLocalization u v i)
    (p.eval₂ (algebraMap (A u v) (Q u v)) (variableClass u v)) =
      p.eval₂ (localCoefficients u v i) (localVariable u v i) at he
  rw [← he]
  change algebraMap _ _ (MvPolynomial.aeval (variableClass u v) p) = _
  rw [h]
  rfl

private theorem homogeneousEvaluation_scale {S : Type*} [CommRing S] (f : A u v →+* S) (z : Fin 2 → S) (s : S)
    {p : GradedIncidenceAmbient u v} {n : ℕ} (hp : p.IsHomogeneous n) :
    p.eval₂ f (fun j => s * z j) = s ^ n * p.eval₂ f z := by
  classical
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hn : ∑ j, d j = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hd)
  simp only [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hn]
  ring

private def dehomogeneousVariables (i j : Fin 2) : Polynomial (A u v) := if j = i then 1 else Polynomial.X

private theorem chartValue_dehomogeneous (i : Fin 2) (p : GradedIncidenceAmbient u v) (n : ℕ)
    (hp : p.IsHomogeneous n) :
    chartValue u v i (polynomialToIncidenceProjChart u v i (p.eval₂ Polynomial.C (dehomogeneousVariables u v i))) =
      chartInverse u v i ^ n * algebraMap (Q u v) (FullLocalization u v i)
        (Ideal.Quotient.mk (gradedIncidenceIdeal u v) p) := by
  let f := (chartValue u v i).comp (polynomialToIncidenceProjChart u v i)
  have he := MvPolynomial.eval₂_comp_left f Polynomial.C (dehomogeneousVariables u v i) p
  change f (p.eval₂ Polynomial.C (dehomogeneousVariables u v i)) = _
  rw [he]
  have hcoeff : f.comp Polynomial.C = localCoefficients u v i := by
    apply RingHom.ext
    intro c
    change chartValue u v i (Polynomial.eval₂RingHom (incidenceProjChartCoefficients u v i)
      (incidenceProjChartRatio u v i (opposite i)) (Polynomial.C c)) = _
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact chartValue_coefficients u v i c
  have hvars : (⇑f ∘ dehomogeneousVariables u v i) =
      fun j => chartInverse u v i * localVariable u v i j := by
    funext j
    change f (dehomogeneousVariables u v i j) = _
    by_cases h : j = i
    · subst j
      simp [dehomogeneousVariables, chartInverse_mul_active]
    · simp only [dehomogeneousVariables, h, ↓reduceIte]
      have hj : opposite i = j := by fin_cases i <;> fin_cases j <;> simp_all [opposite]
      change chartValue u v i (Polynomial.eval₂RingHom (incidenceProjChartCoefficients u v i)
        (incidenceProjChartRatio u v i (opposite i)) Polynomial.X) = _
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, hj, chartValue_ratio]
  rw [hcoeff, hvars, homogeneousEvaluation_scale u v _ _ _ hp, localEvaluation]

/-- Every actual homogeneous chart fraction is a polynomial in its ratio over the original node. -/
theorem polynomialToIncidenceProjChart_surjective (i : Fin 2) : Function.Surjective (polynomialToIncidenceProjChart u v i) := by
  intro z
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (gradedIncidenceGrading u v) (gradedIncidence_variable_degreeOne u v i) z
  have ha' : a ∈ gradedIncidenceGrading u v n := by simpa using ha
  obtain ⟨p, hp, hpa⟩ := ha'
  change Ideal.Quotient.mk (gradedIncidenceIdeal u v) p = a at hpa
  subst a
  refine ⟨p.eval₂ Polynomial.C (dehomogeneousVariables u v i), ?_⟩
  apply HomogeneousLocalization.val_injective
  change chartValue u v i (polynomialToIncidenceProjChart u v i (p.eval₂ Polynomial.C (dehomogeneousVariables u v i))) = _
  rw [chartValue_dehomogeneous u v i p n hp]
  change (Localization.mk 1 ⟨variableClass u v i, _⟩ : FullLocalization u v i) ^ n *
    Localization.mk (Ideal.Quotient.mk (gradedIncidenceIdeal u v) p) 1 =
      Localization.mk (Ideal.Quotient.mk (gradedIncidenceIdeal u v) p) ⟨variableClass u v i ^ n, _⟩
  rw [Localization.mk_pow, Localization.mk_mul]
  simp

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
