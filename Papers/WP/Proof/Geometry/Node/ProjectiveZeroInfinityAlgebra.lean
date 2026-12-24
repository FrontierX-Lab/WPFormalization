import Papers.WP.Proof.Geometry.Node.ProjectiveZeroComparison
import Papers.WP.Proof.Geometry.Node.ProjectiveNodeComponentMaps

/-! The actual X/Y charts of Proj(K[X,Y,Z]/XY) are K[z].
No specialization section for the total family is used. -/
noncomputable section
namespace WP.Geometry.ProjectiveZeroInfinity
open Polynomial HomogeneousLocalization AlgebraicGeometry CategoryTheory
open ProjectiveNode ProjectiveNodeComponents
open scoped Polynomial.Bivariate WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveZeroInfinity
variable (K : Type*) [CommRing K] (b : Bool)

abbrev ChartRing := HomogeneousLocalization.Away (grading K) (variableClass K (activeIndex b))
def chart : (conic K).Opens := Proj.basicOpen (grading K) (variableClass K (activeIndex b))
def groundMap : K →+* ChartRing K b :=
  (HomogeneousLocalization.fromZeroRingHom (grading K) _).comp
    (algebraMap (K) (grading K 0))
scoped instance (priority := 2000) chartAlgebra : Algebra (K) (ChartRing K b) :=
  (groundMap K b).toAlgebra
scoped instance (priority := 2000) chartModule : Module (K) (ChartRing K b) :=
  (groundMap K b).toAlgebra.toModule
scoped instance (priority := 2000) chartSMul : SMul (K) (ChartRing K b) :=
  (groundMap K b).toAlgebra.toSMul
open scoped WP.Geometry.ProjectiveZeroInfinity

def coordinate (i : Fin 3) : ChartRing K b :=
  Away.mk (grading K) (variableClass_degree_one K (activeIndex b)) 1 (variableClass K i)
    (by simpa using variableClass_degree_one K i)

@[simp] theorem coordinate_active : coordinate K b (activeIndex b) = 1 := by
  apply HomogeneousLocalization.val_injective
  simp only [coordinate, Away.val_mk, pow_one, HomogeneousLocalization.val_one]
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_self _ _

@[simp] theorem coordinate_killed : coordinate K b (killedIndex b) = 0 := by
  have h : coordinate K b (activeIndex b) * coordinate K b (killedIndex b) = 0 := by
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.val_mul, coordinate, Away.val_mk,
      HomogeneousLocalization.val_zero]
    rw [Localization.mk_mul]
    have hz : variableClass K (activeIndex b) * variableClass K (killedIndex b) = 0 := by
      cases b
      · exact x_mul_y K
      · exact (mul_comm _ _).trans (x_mul_y K)
    simp only [hz, Localization.mk_zero]
  simpa only [coordinate_active, one_mul] using h

def dehomogeneousVariables : Fin 3 → Polynomial K :=
  ![if b then 0 else 1, if b then 1 else 0, X]

def polynomialToChart : Polynomial (K) →ₐ[K] ChartRing K b :=
  Polynomial.aeval (coordinate K b 2)

def dehomogeneous : CoordinateRing K →ₐ[K] Polynomial (K) :=
  Ideal.Quotient.liftₐ _
    (MvPolynomial.aeval (dehomogeneousVariables K b)) (by
      change equationIdeal K ≤ RingHom.ker
        (MvPolynomial.aeval (dehomogeneousVariables K b)).toRingHom
      rw [equationIdeal, Ideal.span_le]
      intro p hp
      rcases Set.mem_singleton_iff.mp hp with rfl
      change (MvPolynomial.aeval (dehomogeneousVariables K b)) (equation K) = 0
      cases b <;> simp [equation, dehomogeneousVariables])

@[simp] theorem dehomogeneous_variable (i : Fin 3) :
    dehomogeneous K b (variableClass K i) =
      (dehomogeneousVariables K b) i := by
  change (MvPolynomial.aeval (dehomogeneousVariables K b)) (MvPolynomial.X i) = _
  exact MvPolynomial.aeval_X _ _

def chartToPolynomial : ChartRing K b →+* Polynomial (K) :=
  (Localization.awayLift (dehomogeneous K b).toRingHom (variableClass K (activeIndex b))
    (by cases b <;> simp [dehomogeneousVariables, activeIndex])).comp (algebraMap _ (Localization.Away (variableClass K (activeIndex b))))

theorem chartToPolynomial_mk (n : ℕ) (a : CoordinateRing K)
    (ha : a ∈ grading K (n • (1 : ℕ))) :
    chartToPolynomial K b (Away.mk (grading K) (variableClass_degree_one K (activeIndex b)) n a ha) =
      dehomogeneous K b a := by
  change Localization.awayLift (dehomogeneous K b).toRingHom (variableClass K (activeIndex b))
    (by cases b <;> simp [dehomogeneousVariables, activeIndex]) (Localization.mk a ⟨variableClass K (activeIndex b) ^ n, n, rfl⟩) =
      (dehomogeneous K b).toRingHom a
  have h : (dehomogeneous K b).toRingHom (variableClass K (activeIndex b)) * 1 = 1 := by cases b <;> simp [dehomogeneousVariables, activeIndex]
  simpa only [one_pow, mul_one] using
    Localization.awayLift_mk (dehomogeneous K b).toRingHom (variableClass K (activeIndex b)) a 1 h n

@[simp] theorem chartToPolynomial_coordinate (i : Fin 3) :
    chartToPolynomial K b (coordinate K b i) =
      (dehomogeneousVariables K b) i :=
  (chartToPolynomial_mk K b 1 _ _).trans (dehomogeneous_variable K b i)

theorem chartToPolynomial_ground (p : K) :
    chartToPolynomial K b (algebraMap (K) (ChartRing K b) p) = C p := by
  change chartToPolynomial K b (Away.mk (grading K) (variableClass_degree_one K (activeIndex b)) 0
    (algebraMap (K) (CoordinateRing K) p)
      (SetLike.algebraMap_mem_graded (grading K) p)) = _
  rw [chartToPolynomial_mk]
  exact (dehomogeneous K b).commutes p

def chartToPolynomialAlgHom : ChartRing K b →ₐ[K] Polynomial (K) where
  __ := chartToPolynomial K b
  commutes' := chartToPolynomial_ground K b

theorem chartToPolynomial_polynomial (p : Polynomial (K)) :
    chartToPolynomial K b (polynomialToChart K b p) = p := by
  have h : (chartToPolynomialAlgHom K b).comp (polynomialToChart K b) = AlgHom.id _ _ := by
    apply Polynomial.algHom_ext
    change chartToPolynomial K b (Polynomial.aeval (coordinate K b 2) X) = X
    rw [Polynomial.aeval_X, chartToPolynomial_coordinate]
    rfl
  exact AlgHom.congr_fun h p

theorem polynomialToChart_dehomogeneous (p : Ambient K) :
    polynomialToChart K b (dehomogeneous K b (Ideal.Quotient.mk (equationIdeal K) p)) =
      MvPolynomial.aeval (coordinate K b) p := by
  have h : ((polynomialToChart K b).comp (dehomogeneous K b)).comp
      (Ideal.Quotient.mkₐ (K) (equationIdeal K)) =
      MvPolynomial.aeval (coordinate K b) := by
    apply MvPolynomial.algHom_ext
    intro i
    change polynomialToChart K b (dehomogeneous K b (variableClass K i)) = _
    rw [dehomogeneous_variable, MvPolynomial.aeval_X]
    have h0 := coordinate_active K b
    have h1 := coordinate_killed K b
    fin_cases i <;> cases b <;>
      simp_all [polynomialToChart, dehomogeneousVariables, activeIndex, killedIndex]
  exact AlgHom.congr_fun h p

theorem homogeneous_eval_scale {S : Type*} [CommRing S]
    (f : K →+* S) (v : Fin 3 → S) (u : S) {p : ProjectiveNode.Ambient K} {n : ℕ}
    (hp : p.IsHomogeneous n) :
    p.eval₂ f (fun i => u * v i) = u ^ n * p.eval₂ f v := by
  classical
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hn : ∑ i, d i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hd)
  simp only [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hn]
  ring

private abbrev ChartLocalization := Localization.Away (variableClass K (activeIndex b))
private def chartValue : ChartRing K b →+* ChartLocalization K b := algebraMap _ _
private def chartInverse : ChartLocalization K b :=
  Localization.mk 1 ⟨variableClass K (activeIndex b), Submonoid.mem_powers _⟩
private def localVariable (i : Fin 3) : ChartLocalization K b :=
  algebraMap (CoordinateRing K) (ChartLocalization K b) (variableClass K i)
private def localGround : K →+* ChartLocalization K b :=
  (algebraMap (CoordinateRing K) (ChartLocalization K b)).comp
    (algebraMap (K) (CoordinateRing K))

private theorem chartValue_coordinate (i : Fin 3) :
    chartValue K b (coordinate K b i) = chartInverse K b * localVariable K b i := by
  change Localization.mk (variableClass K i) ⟨variableClass K (activeIndex b) ^ 1, _⟩ =
    Localization.mk 1 ⟨variableClass K (activeIndex b), _⟩ * Localization.mk (variableClass K i) 1
  rw [Localization.mk_mul]
  simp

private theorem chartInverse_mul_active : chartInverse K b * localVariable K b (activeIndex b) = 1 := by
  change Localization.mk 1 ⟨variableClass K (activeIndex b), _⟩ *
    algebraMap (CoordinateRing K) (ChartLocalization K b) (variableClass K (activeIndex b)) = 1
  rw [Localization.mk_eq_mk']
  exact (mul_comm _ _).trans
    (IsLocalization.Away.mul_invSelf (S := ChartLocalization K b) (variableClass K (activeIndex b)))

private theorem chartValue_ground (p : K) :
    chartValue K b (algebraMap (K) (ChartRing K b) p) = localGround K b p := by
  change Localization.mk (algebraMap (K) (CoordinateRing K) p) 1 = _
  rfl

private theorem local_eval (p : Ambient K) :
    p.eval₂ (localGround K b) (localVariable K b) =
      algebraMap (CoordinateRing K) (ChartLocalization K b) (Ideal.Quotient.mk (equationIdeal K) p) := by
  have h : MvPolynomial.aeval (variableClass K) =
      Ideal.Quotient.mkₐ (K) (equationIdeal K) := by
    apply MvPolynomial.algHom_ext
    intro i
    exact MvPolynomial.aeval_X _ i
  have he := MvPolynomial.eval₂_comp_left
    (algebraMap (CoordinateRing K) (ChartLocalization K b))
    (algebraMap (K) (CoordinateRing K)) (variableClass K) p
  change algebraMap (CoordinateRing K) (ChartLocalization K b)
    (p.eval₂ (algebraMap (K) (CoordinateRing K)) (variableClass K)) =
      p.eval₂ (localGround K b) (localVariable K b) at he
  rw [← he]
  change algebraMap _ _ (MvPolynomial.aeval (variableClass K) p) = _
  rw [h]
  rfl

private theorem chartValue_polynomial_dehomogeneous (p : Ambient K) (n : ℕ)
    (hp : p.IsHomogeneous n) :
    chartValue K b (polynomialToChart K b
      (dehomogeneous K b (Ideal.Quotient.mk (equationIdeal K) p))) =
      chartInverse K b ^ n * algebraMap (CoordinateRing K) (ChartLocalization K b)
        (Ideal.Quotient.mk (equationIdeal K) p) := by
  rw [polynomialToChart_dehomogeneous, MvPolynomial.map_aeval]
  have hg : (chartValue K b).comp (algebraMap (K) (ChartRing K b)) = localGround K b := by
    apply RingHom.ext
    intro p
    exact chartValue_ground K b p
  have hv : (fun i => chartValue K b (coordinate K b i)) =
      fun i => chartInverse K b * localVariable K b i := by
    funext i
    exact chartValue_coordinate K b i
  rw [hg, hv]
  change p.eval₂ (localGround K b) (fun i => chartInverse K b * localVariable K b i) = _
  rw [homogeneous_eval_scale _ _ _ _ hp, local_eval]

theorem polynomialToChart_chartToPolynomial (a : ChartRing K b) :
    polynomialToChart K b (chartToPolynomial K b a) = a := by
  obtain ⟨n, a, ha, rfl⟩ :=
    Away.mk_surjective (grading K) (variableClass_degree_one K (activeIndex b)) a
  rw [chartToPolynomial_mk]
  have ha' : a ∈ grading K n := by simpa using ha
  obtain ⟨p, hp, hpa⟩ := ha'
  change Ideal.Quotient.mk (equationIdeal K) p = a at hpa
  subst a
  apply HomogeneousLocalization.val_injective
  change chartValue K b (polynomialToChart K b (dehomogeneous K b
    (Ideal.Quotient.mk (equationIdeal K) p))) = _
  rw [chartValue_polynomial_dehomogeneous K b p n hp]
  change (Localization.mk 1 ⟨variableClass K (activeIndex b), _⟩ : ChartLocalization K b) ^ n *
    Localization.mk (Ideal.Quotient.mk (equationIdeal K) p) 1 =
      Localization.mk (Ideal.Quotient.mk (equationIdeal K) p) ⟨variableClass K (activeIndex b) ^ n, _⟩
  rw [Localization.mk_pow, Localization.mk_mul]
  simp

def chartPolynomialEquiv : ChartRing K b ≃ₐ[K] Polynomial (K) where
  __ := chartToPolynomialAlgHom K b
  invFun := polynomialToChart K b
  left_inv := polynomialToChart_chartToPolynomial K b
  right_inv := chartToPolynomial_polynomial K b

end WP.Geometry.ProjectiveZeroInfinity
