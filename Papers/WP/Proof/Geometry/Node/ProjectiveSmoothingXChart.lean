import Papers.WP.Proof.Geometry.Node.ProjectiveSmoothingZChart

/-! The actual X-nonvanishing homogeneous chart is B[z], B=K[T], by
X=1, Y=Tz², Z=z. Its scalar is the unchanged coefficient map from B. -/
noncomputable section
namespace WP.Geometry.ProjectiveSmoothing
open Polynomial HomogeneousLocalization AlgebraicGeometry CategoryTheory
open scoped Polynomial.Bivariate WP.Geometry.ProjectiveSmoothing
variable (K : Type*) [CommRing K]

abbrev XChartRing := HomogeneousLocalization.Away (grading K) (variableClass K 0)
def xChart : (totalScheme K).Opens := Proj.basicOpen (grading K) (variableClass K 0)
def xGroundMap : Base K →+* XChartRing K :=
  (HomogeneousLocalization.fromZeroRingHom (grading K) _).comp
    (algebraMap (Base K) (grading K 0))
scoped instance (priority := 2000) xChartAlgebra : Algebra (Base K) (XChartRing K) :=
  (xGroundMap K).toAlgebra
scoped instance (priority := 2000) xChartModule : Module (Base K) (XChartRing K) :=
  (xGroundMap K).toAlgebra.toModule
scoped instance (priority := 2000) xChartSMul : SMul (Base K) (XChartRing K) :=
  (xGroundMap K).toAlgebra.toSMul
open scoped WP.Geometry.ProjectiveSmoothing

def xCoordinate (i : Fin 3) : XChartRing K :=
  Away.mk (grading K) (variableClass_degree_one K 0) 1 (variableClass K i)
    (by simpa using variableClass_degree_one K i)

@[simp] theorem xCoordinate_x : xCoordinate K 0 = 1 := by
  apply HomogeneousLocalization.val_injective
  simp only [xCoordinate, Away.val_mk, pow_one, HomogeneousLocalization.val_one]
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_self _ _

theorem xCoordinate_y : xCoordinate K 1 =
    algebraMap (Base K) (XChartRing K) X * xCoordinate K 2 ^ 2 := by
  have h : xCoordinate K 0 * xCoordinate K 1 =
      algebraMap (Base K) (XChartRing K) X * xCoordinate K 2 ^ 2 := by
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      xCoordinate, Away.val_mk]
    change Localization.mk (variableClass K 0) ⟨variableClass K 0 ^ 1, _⟩ *
      Localization.mk (variableClass K 1) ⟨variableClass K 0 ^ 1, _⟩ =
      Localization.mk (algebraMap (Base K) (CoordinateRing K) X) 1 *
        (Localization.mk (variableClass K 2) ⟨variableClass K 0 ^ 1, _⟩) ^ 2
    rw [Localization.mk_pow, Localization.mk_mul, Localization.mk_mul, x_mul_y]
    simp only [pow_one, one_mul, pow_two]
  simpa only [xCoordinate_x, one_mul] using h

def polynomialToXChart : Polynomial (Base K) →ₐ[Base K] XChartRing K :=
  Polynomial.aeval (xCoordinate K 2)

def xDehomogeneous : CoordinateRing K →ₐ[Base K] Polynomial (Base K) :=
  Ideal.Quotient.liftₐ _
    (MvPolynomial.aeval ![1, C (X : Base K) * X ^ 2, X]) (by
      change equationIdeal K ≤ RingHom.ker
        (MvPolynomial.aeval ![1, C (X : Base K) * X ^ 2, (X : Polynomial (Base K))]).toRingHom
      rw [equationIdeal, Ideal.span_le]
      intro p hp
      rcases Set.mem_singleton_iff.mp hp with rfl
      change (MvPolynomial.aeval ![1, C (X : Base K) * X ^ 2,
        (X : Polynomial (Base K))]) (equation K) = 0
      simp [equation])

@[simp] theorem xDehomogeneous_variable (i : Fin 3) :
    xDehomogeneous K (variableClass K i) =
      ![1, C (X : Base K) * X ^ 2, (X : Polynomial (Base K))] i := by
  change (MvPolynomial.aeval ![1, C (X : Base K) * X ^ 2,
    (X : Polynomial (Base K))]) (MvPolynomial.X i) = _
  exact MvPolynomial.aeval_X _ _

def xChartToPolynomial : XChartRing K →+* Polynomial (Base K) :=
  (Localization.awayLift (xDehomogeneous K).toRingHom (variableClass K 0)
    (by simp)).comp (algebraMap _ (Localization.Away (variableClass K 0)))

theorem xChartToPolynomial_mk (n : ℕ) (a : CoordinateRing K)
    (ha : a ∈ grading K (n • (1 : ℕ))) :
    xChartToPolynomial K (Away.mk (grading K) (variableClass_degree_one K 0) n a ha) =
      xDehomogeneous K a := by
  change Localization.awayLift (xDehomogeneous K).toRingHom (variableClass K 0)
    (by simp) (Localization.mk a ⟨variableClass K 0 ^ n, n, rfl⟩) =
      (xDehomogeneous K).toRingHom a
  have h : (xDehomogeneous K).toRingHom (variableClass K 0) * 1 = 1 := by simp
  simpa only [one_pow, mul_one] using
    Localization.awayLift_mk (xDehomogeneous K).toRingHom (variableClass K 0) a 1 h n

@[simp] theorem xChartToPolynomial_coordinate (i : Fin 3) :
    xChartToPolynomial K (xCoordinate K i) =
      ![1, C (X : Base K) * X ^ 2, (X : Polynomial (Base K))] i :=
  (xChartToPolynomial_mk K 1 _ _).trans (xDehomogeneous_variable K i)

theorem xChartToPolynomial_ground (p : Base K) :
    xChartToPolynomial K (algebraMap (Base K) (XChartRing K) p) = C p := by
  change xChartToPolynomial K (Away.mk (grading K) (variableClass_degree_one K 0) 0
    (algebraMap (Base K) (CoordinateRing K) p)
      (SetLike.algebraMap_mem_graded (grading K) p)) = _
  rw [xChartToPolynomial_mk]
  exact (xDehomogeneous K).commutes p

def xChartToPolynomialAlgHom : XChartRing K →ₐ[Base K] Polynomial (Base K) where
  __ := xChartToPolynomial K
  commutes' := xChartToPolynomial_ground K

theorem xChartToPolynomial_polynomial (p : Polynomial (Base K)) :
    xChartToPolynomial K (polynomialToXChart K p) = p := by
  have h : (xChartToPolynomialAlgHom K).comp (polynomialToXChart K) = AlgHom.id _ _ := by
    apply Polynomial.algHom_ext
    change xChartToPolynomial K (Polynomial.aeval (xCoordinate K 2) X) = X
    rw [Polynomial.aeval_X, xChartToPolynomial_coordinate]
    rfl
  exact AlgHom.congr_fun h p

theorem polynomialToXChart_dehomogeneous (p : Ambient K) :
    polynomialToXChart K (xDehomogeneous K (Ideal.Quotient.mk (equationIdeal K) p)) =
      MvPolynomial.aeval ![1, xCoordinate K 1, xCoordinate K 2] p := by
  have h : ((polynomialToXChart K).comp (xDehomogeneous K)).comp
      (Ideal.Quotient.mkₐ (Base K) (equationIdeal K)) =
      MvPolynomial.aeval ![1, xCoordinate K 1, xCoordinate K 2] := by
    apply MvPolynomial.algHom_ext
    intro i
    change polynomialToXChart K (xDehomogeneous K (variableClass K i)) = _
    rw [xDehomogeneous_variable, MvPolynomial.aeval_X]
    fin_cases i <;> simp [polynomialToXChart, xCoordinate_y]
  exact AlgHom.congr_fun h p

private abbrev XLocalization := Localization.Away (variableClass K 0)
private def xValue : XChartRing K →+* XLocalization K := algebraMap _ _
private def xInverse : XLocalization K :=
  Localization.mk 1 ⟨variableClass K 0, Submonoid.mem_powers _⟩
private def xLocalVariable (i : Fin 3) : XLocalization K :=
  algebraMap (CoordinateRing K) (XLocalization K) (variableClass K i)
private def xLocalGround : Base K →+* XLocalization K :=
  (algebraMap (CoordinateRing K) (XLocalization K)).comp
    (algebraMap (Base K) (CoordinateRing K))

private theorem xValue_coordinate (i : Fin 3) :
    xValue K (xCoordinate K i) = xInverse K * xLocalVariable K i := by
  change Localization.mk (variableClass K i) ⟨variableClass K 0 ^ 1, _⟩ =
    Localization.mk 1 ⟨variableClass K 0, _⟩ * Localization.mk (variableClass K i) 1
  rw [Localization.mk_mul]
  simp

private theorem xInverse_mul_x : xInverse K * xLocalVariable K 0 = 1 := by
  change Localization.mk 1 ⟨variableClass K 0, _⟩ *
    algebraMap (CoordinateRing K) (XLocalization K) (variableClass K 0) = 1
  rw [Localization.mk_eq_mk']
  exact (mul_comm _ _).trans
    (IsLocalization.Away.mul_invSelf (S := XLocalization K) (variableClass K 0))

private theorem xValue_ground (p : Base K) :
    xValue K (algebraMap (Base K) (XChartRing K) p) = xLocalGround K p := by
  change Localization.mk (algebraMap (Base K) (CoordinateRing K) p) 1 = _
  rfl

private theorem xLocal_eval (p : Ambient K) :
    p.eval₂ (xLocalGround K) (xLocalVariable K) =
      algebraMap (CoordinateRing K) (XLocalization K) (Ideal.Quotient.mk (equationIdeal K) p) := by
  have h : MvPolynomial.aeval (variableClass K) =
      Ideal.Quotient.mkₐ (Base K) (equationIdeal K) := by
    apply MvPolynomial.algHom_ext
    intro i
    exact MvPolynomial.aeval_X _ i
  have he := MvPolynomial.eval₂_comp_left
    (algebraMap (CoordinateRing K) (XLocalization K))
    (algebraMap (Base K) (CoordinateRing K)) (variableClass K) p
  change algebraMap (CoordinateRing K) (XLocalization K)
    (p.eval₂ (algebraMap (Base K) (CoordinateRing K)) (variableClass K)) =
      p.eval₂ (xLocalGround K) (xLocalVariable K) at he
  rw [← he]
  change algebraMap _ _ (MvPolynomial.aeval (variableClass K) p) = _
  rw [h]
  rfl

private theorem xValue_polynomial_dehomogeneous (p : Ambient K) (n : ℕ)
    (hp : p.IsHomogeneous n) :
    xValue K (polynomialToXChart K
      (xDehomogeneous K (Ideal.Quotient.mk (equationIdeal K) p))) =
      xInverse K ^ n * algebraMap (CoordinateRing K) (XLocalization K)
        (Ideal.Quotient.mk (equationIdeal K) p) := by
  rw [polynomialToXChart_dehomogeneous, MvPolynomial.map_aeval]
  have hg : (xValue K).comp (algebraMap (Base K) (XChartRing K)) = xLocalGround K := by
    apply RingHom.ext
    intro p
    exact xValue_ground K p
  have hv : (fun i => xValue K (![1, xCoordinate K 1, xCoordinate K 2] i)) =
      fun i => xInverse K * xLocalVariable K i := by
    funext i
    fin_cases i
    · simpa using (xInverse_mul_x K).symm
    · exact xValue_coordinate K 1
    · exact xValue_coordinate K 2
  rw [hg, hv]
  change p.eval₂ (xLocalGround K) (fun i => xInverse K * xLocalVariable K i) = _
  rw [homogeneous_eval_scale _ _ _ _ hp, xLocal_eval]

theorem polynomialToXChart_xChartToPolynomial (a : XChartRing K) :
    polynomialToXChart K (xChartToPolynomial K a) = a := by
  obtain ⟨n, a, ha, rfl⟩ :=
    Away.mk_surjective (grading K) (variableClass_degree_one K 0) a
  rw [xChartToPolynomial_mk]
  have ha' : a ∈ grading K n := by simpa using ha
  obtain ⟨p, hp, hpa⟩ := ha'
  change Ideal.Quotient.mk (equationIdeal K) p = a at hpa
  subst a
  apply HomogeneousLocalization.val_injective
  change xValue K (polynomialToXChart K (xDehomogeneous K
    (Ideal.Quotient.mk (equationIdeal K) p))) = _
  rw [xValue_polynomial_dehomogeneous K p n hp]
  change (Localization.mk 1 ⟨variableClass K 0, _⟩ : XLocalization K) ^ n *
    Localization.mk (Ideal.Quotient.mk (equationIdeal K) p) 1 =
      Localization.mk (Ideal.Quotient.mk (equationIdeal K) p) ⟨variableClass K 0 ^ n, _⟩
  rw [Localization.mk_pow, Localization.mk_mul]
  simp

def xChartPolynomialEquiv : XChartRing K ≃ₐ[Base K] Polynomial (Base K) where
  __ := xChartToPolynomialAlgHom K
  invFun := polynomialToXChart K
  left_inv := polynomialToXChart_xChartToPolynomial K
  right_inv := xChartToPolynomial_polynomial K

end WP.Geometry.ProjectiveSmoothing
