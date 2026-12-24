import Papers.WP.Proof.Geometry.Node.ProjectiveSmoothingScheme
import Papers.WP.Proof.Geometry.Node.NodeBaseChangeScalars

/-! Genuine dehomogenization at Z=1 and its inverse polynomial-coordinate map.
Every B=K[T] scalar on the old affine plane is the original T↦xy map. -/
noncomputable section
namespace WP.Geometry.ProjectiveSmoothing
open Polynomial HomogeneousLocalization NodeAlgebra NodeSmoothing
open scoped Polynomial.Bivariate WP.Geometry.ProjectiveSmoothing WP.Geometry.NodeBaseChange
variable (K : Type*) [CommRing K]

def chartCoordinate (i : Fin 3) : ChartRing K :=
  Away.mk (grading K) (variableClass_degree_one K 2) 1 (variableClass K i)
    (by simpa using variableClass_degree_one K i)

theorem chartCoordinate_xy : chartCoordinate K 0 * chartCoordinate K 1 =
    algebraMap (Base K) (ChartRing K) Polynomial.X := by
  apply HomogeneousLocalization.val_injective
  simp only [chartCoordinate, HomogeneousLocalization.val_mul, Away.val_mk, Localization.mk_mul]
  rw [x_mul_y]
  change Localization.mk (algebraMap (Base K) (CoordinateRing K) X * variableClass K 2 ^ 2)
    ⟨variableClass K 2 ^ 1 * variableClass K 2 ^ 1, _⟩ =
      Localization.mk (algebraMap (Base K) (CoordinateRing K) X) 1
  simp only [pow_one, ← pow_two]
  rw [Localization.mk_eq_mk', IsLocalization.mk'_one]
  exact IsLocalization.mk'_mul_cancel_right
    (S := Localization.Away (variableClass K 2)) (M := Submonoid.powers (variableClass K 2))
    (algebraMap (Base K) (CoordinateRing K) X) ⟨variableClass K 2 ^ 2, 2, rfl⟩

def affineToChart : K[X][Y] →ₐ[K] ChartRing K where
  __ := Polynomial.eval₂RingHom (Polynomial.aeval (chartCoordinate K 0)).toRingHom
    (chartCoordinate K 1)
  commutes' c := by simp [Polynomial.algebraMap_eq]

@[simp] theorem affineToChart_inner : affineToChart K (innerX K) = chartCoordinate K 0 := by
  simp [affineToChart, innerX]
@[simp] theorem affineToChart_outer : affineToChart K (outerY K) = chartCoordinate K 1 := by
  simp [affineToChart, outerY]

theorem affineToChart_parameter (p : Base K) :
    affineToChart K (parameterMap K p) = algebraMap (Base K) (ChartRing K) p := by
  have h : (affineToChart K).comp (parameterMap K) =
      IsScalarTower.toAlgHom K (Base K) (ChartRing K) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, parameterMap_X]
    change affineToChart K (innerX K * outerY K) =
      algebraMap (Base K) (ChartRing K) X
    rw [map_mul, affineToChart_inner, affineToChart_outer]
    exact chartCoordinate_xy K
  exact AlgHom.congr_fun h p

def affineToChartBase : K[X][Y] →ₐ[Base K] ChartRing K where
  __ := (affineToChart K).toRingHom
  commutes' := affineToChart_parameter K

def dehomogeneous : CoordinateRing K →ₐ[Base K] K[X][Y] :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![innerX K, outerY K, 1]) (by
    change equationIdeal K ≤ RingHom.ker
      (MvPolynomial.aeval ![innerX K, outerY K, (1 : K[X][Y])]).toRingHom
    rw [equationIdeal, Ideal.span_le]
    intro p hp
    rcases Set.mem_singleton_iff.mp hp with rfl
    change (MvPolynomial.aeval ![innerX K, outerY K, (1 : K[X][Y])]) (equation K) = 0
    simp [equation, NodeBaseChange.parameter_algebraMap])

@[simp] theorem dehomogeneous_variable (i : Fin 3) :
    dehomogeneous K (variableClass K i) = ![innerX K, outerY K, 1] i := by
  change (MvPolynomial.aeval ![innerX K, outerY K, (1 : K[X][Y])]) (MvPolynomial.X i) = _
  exact MvPolynomial.aeval_X _ _

@[simp] theorem dehomogeneous_z : (dehomogeneous K).toRingHom (variableClass K 2) = 1 :=
  dehomogeneous_variable K 2

def localDehomogeneous : Localization.Away (variableClass K 2) →+* K[X][Y] :=
  Localization.awayLift (dehomogeneous K).toRingHom (variableClass K 2)
    (by rw [dehomogeneous_z]; exact isUnit_one)

def chartToAffine : ChartRing K →+* K[X][Y] :=
  (localDehomogeneous K).comp (algebraMap _ (Localization.Away (variableClass K 2)))

theorem chartToAffine_mk (n : ℕ) (a : CoordinateRing K) (ha : a ∈ grading K (n • (1 : ℕ))) :
    chartToAffine K (Away.mk (grading K) (variableClass_degree_one K 2) n a ha) =
      dehomogeneous K a := by
  change Localization.awayLift (dehomogeneous K).toRingHom (variableClass K 2)
    (by rw [dehomogeneous_z]; exact isUnit_one)
    (Localization.mk a ⟨variableClass K 2 ^ n, n, rfl⟩) = (dehomogeneous K).toRingHom a
  have hv : (dehomogeneous K).toRingHom (variableClass K 2) * 1 = 1 := by simp
  simpa only [one_pow, mul_one] using
    Localization.awayLift_mk (dehomogeneous K).toRingHom (variableClass K 2) a 1 hv n

@[simp] theorem chartToAffine_coordinate (i : Fin 3) :
    chartToAffine K (chartCoordinate K i) = ![innerX K, outerY K, 1] i :=
  (chartToAffine_mk K 1 _ _).trans (dehomogeneous_variable K i)

theorem chartToAffine_ground (p : Base K) :
    chartToAffine K (algebraMap (Base K) (ChartRing K) p) = parameterMap K p := by
  change chartToAffine K (Away.mk (grading K) (variableClass_degree_one K 2) 0
    (algebraMap (Base K) (CoordinateRing K) p)
      (SetLike.algebraMap_mem_graded (grading K) p)) = _
  rw [chartToAffine_mk]
  exact (dehomogeneous K).commutes p

def chartToAffineBase : ChartRing K →ₐ[Base K] K[X][Y] where
  __ := chartToAffine K
  commutes' := chartToAffine_ground K

end WP.Geometry.ProjectiveSmoothing
