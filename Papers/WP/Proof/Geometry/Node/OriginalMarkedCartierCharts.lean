import Papers.WP.Proof.Geometry.Node.OriginalMarkedCollision
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.GroupWithZero.Regular
import Mathlib.Algebra.Regular.Prod
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! Genuine local equations, kernels and specialization regularity of the original marks. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.OriginalMarkedCartier
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ProjectiveSmoothingSections
open scoped Polynomial.Bivariate WP.Geometry.ProjectiveSmoothing WP.Geometry.ProjectiveZeroFiber

section Polynomial
variable {R S : Type*} [CommRing R] [CommRing S]

def infinityNumerator (c : R) : Polynomial R := X * (X - 1) * (C c * X - 1)

theorem infinityNumerator_expanded (c : R) :
    infinityNumerator c = C c * X ^ 3 - C (c + 1) * X ^ 2 + X := by
  simp only [infinityNumerator, map_add, map_one]
  ring

@[simp] theorem infinityNumerator_coeff_one (c : R) : (infinityNumerator c).coeff 1 = 1 := by
  rw [infinityNumerator_expanded]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X]
  norm_num

@[simp] theorem infinityNumerator_map (f : R →+* S) (c : R) :
    (infinityNumerator c).map f = infinityNumerator (f c) := by
  simp [infinityNumerator]

@[simp] theorem infinityNumerator_zero (c : R) : (infinityNumerator c).eval 0 = 0 := by
  simp [infinityNumerator]

@[simp] theorem infinityNumerator_one (c : R) : (infinityNumerator c).eval 1 = 0 := by
  simp [infinityNumerator]

theorem infinityNumerator_ne_zero [Nontrivial R] (c : R) : infinityNumerator c ≠ 0 := by
  intro h
  have hh := congrArg (fun p : Polynomial R => p.coeff 1) h
  simp at hh

theorem infinityNumerator_regular [IsDomain R] (c : R) : IsRegular (infinityNumerator c) :=
  IsRegular.of_ne_zero (infinityNumerator_ne_zero c)

theorem infinityNumerator_homogeneous_chart (c : R) :
    X * (1 + C c * X ^ 2 - (C c + 1) * X) = infinityNumerator c := by
  dsimp only [infinityNumerator]
  ring

def regularPrincipalMap (a : R) : R →ₗ[R] (Ideal.span {a} : Ideal R) where
  toFun r := ⟨r * a, Ideal.mem_span_singleton.mpr ⟨r, mul_comm _ _⟩⟩
  map_add' r s := Subtype.ext (add_mul r s a)
  map_smul' r s := Subtype.ext (mul_assoc r s a)

/-- Multiplication by the actual regular generator, including its genuine inverse. -/
def regularPrincipalEquiv (a : R) (ha : IsRegular a) :
    R ≃ₗ[R] (Ideal.span {a} : Ideal R) :=
  LinearEquiv.ofBijective (regularPrincipalMap a) ⟨(by
    intro r s h
    exact ha.right (congrArg Subtype.val h)), (by
    rintro ⟨r, hr⟩
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hr
    refine ⟨s, Subtype.ext ?_⟩
    change s * a = r
    rw [hs, mul_comm])⟩

@[simp] theorem regularPrincipalEquiv_apply (a : R) (ha : IsRegular a) (r : R) :
    ((regularPrincipalEquiv a ha r : Ideal.span {a}) : R) = r * a := rfl

/-- The genuine evaluation on the partial moving-mark domain D(c). -/
def reciprocalEvaluation (c : R) : Polynomial R →+* Localization.Away c :=
  (Localization.awayEquivAdjoin c).symm.toRingHom.comp (AdjoinRoot.mk (C c * X - 1))

theorem reciprocalEvaluation_kernel (c : R) : RingHom.ker (reciprocalEvaluation c) =
    Ideal.span {C c * X - 1} := by
  calc
    _ = RingHom.ker (AdjoinRoot.mk (C c * X - 1)) :=
      RingHom.ker_comp_of_injective _
        (f := (Localization.awayEquivAdjoin c).symm.toRingHom)
        (Localization.awayEquivAdjoin c).symm.injective
    _ = _ := Ideal.mk_ker

@[simp] theorem reciprocalEvaluation_C (c r : R) :
    reciprocalEvaluation c (C r) = algebraMap R (Localization.Away c) r := by
  change (Localization.awayEquivAdjoin c).symm (AdjoinRoot.mk _ (C r)) = _
  rw [AdjoinRoot.mk_C]
  exact (Localization.awayEquivAdjoin c).symm.commutes r

@[simp] theorem reciprocalEvaluation_X (c : R) :
    reciprocalEvaluation c X = IsLocalization.Away.invSelf c := by
  simp [reciprocalEvaluation, Localization.awayEquivAdjoin, AdjoinRoot.liftAlgHom_root]

theorem infinity_coprime_zero (c : R) : IsCoprime (X : Polynomial R) (C c * X - 1) :=
  ⟨C c, -1, by ring⟩

theorem infinity_coprime_one (c : R) (hc : IsUnit (c - 1)) :
    IsCoprime (X - 1 : Polynomial R) (C c * X - 1) := by
  obtain ⟨u, hu⟩ := hc
  let v : (Polynomial R)ˣ := Units.map (C : R →+* Polynomial R) u
  have hv : (v : Polynomial R) = C c - 1 := by
    change C (u : R) = _
    rw [hu, map_sub, map_one]
  refine ⟨-(↑v⁻¹ : Polynomial R) * C c, ↑v⁻¹, ?_⟩
  calc
    _ = (↑v⁻¹ : Polynomial R) * (C c - 1) := by ring
    _ = 1 := by rw [← hv, Units.inv_mul]

/-- All three actual evaluations on a smooth chart; c need not be invertible. -/
theorem infinity_joint_kernel (c : R) (hc : IsUnit (c - 1)) :
    RingHom.ker (evalRingHom (0 : R)) ⊓ RingHom.ker (evalRingHom (1 : R)) ⊓
        RingHom.ker (reciprocalEvaluation c) = Ideal.span {infinityNumerator c} := by
  rw [Polynomial.ker_evalRingHom, Polynomial.ker_evalRingHom, reciprocalEvaluation_kernel,
    map_zero, map_one, sub_zero]
  have h01 : IsCoprime (X : Polynomial R) (X - 1) := ⟨1, -1, by ring⟩
  rw [← Ideal.mul_eq_inf_of_isCoprime
    ((Ideal.isCoprime_span_singleton_iff _ _).mpr h01),
    Ideal.span_singleton_mul_span_singleton]
  rw [← Ideal.mul_eq_inf_of_isCoprime ((Ideal.isCoprime_span_singleton_iff _ _).mpr
    ((infinity_coprime_zero c).mul_left (infinity_coprime_one c hc))),
    Ideal.span_singleton_mul_span_singleton]
  rfl

end Polynomial

universe u
variable (K : Type u) [Field K]

/-- Original X/Z or Y/Z overlap: every genuine moving-chart factorization forces this relation.
No invertibility of T on the whole base is assumed. -/
theorem moving_chart_coordinate_relation {A : Type u} [CommRing A]
    (a : Polynomial K →+* A) (b d : Bool) (h : Polynomial (Polynomial K) →+* A)
    (hh : Spec.map (CommRingCat.ofHom h) ≫ ProjectiveZeroFiber.familyInfinityEmbedding K b =
      Spec.map (CommRingCat.ofHom (a.comp (movingPlaneMap K d).toRingHom)) ≫
        ProjectiveZeroFiber.familyZEmbedding K) :
    h X * a (if b then (if d then X else 1) else (if d then 1 else X)) = 1 := by
  let f : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of
      (ProjectiveZeroFiber.FamilyChartRing K (ProjectiveNodeComponents.activeIndex b))) :=
    Spec.map (CommRingCat.ofHom h) ≫
      Spec.map (CommRingCat.ofHom (ProjectiveZeroFiber.familyInfinityEquiv K b).toRingHom)
  let g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (ProjectiveSmoothing.ChartRing K)) :=
    Spec.map (CommRingCat.ofHom (a.comp (movingPlaneMap K d).toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (ProjectiveSmoothing.chartAffineEquiv K).toRingHom)
  have hs : f ≫ AlgebraicGeometry.Proj.awayι (ProjectiveSmoothing.grading K)
      (ProjectiveSmoothing.variableClass K (ProjectiveNodeComponents.activeIndex b))
      (ProjectiveSmoothing.variableClass_degree_one K _) Nat.zero_lt_one =
    g ≫ AlgebraicGeometry.Proj.awayι (ProjectiveSmoothing.grading K)
      (ProjectiveSmoothing.variableClass K 2)
      (ProjectiveSmoothing.variableClass_degree_one K 2) Nat.zero_lt_one := by
    exact hh
  let l := pullback.lift f g hs ≫
    (AlgebraicGeometry.Proj.pullbackAwayιIso (ProjectiveSmoothing.grading K)
      (ProjectiveSmoothing.variableClass_degree_one K (ProjectiveNodeComponents.activeIndex b))
      Nat.zero_lt_one (ProjectiveSmoothing.variableClass_degree_one K 2) Nat.zero_lt_one rfl).hom
  have hli : l ≫ Spec.map (CommRingCat.ofHom
      (NonzeroProjectiveLine.productFromInfinity K b)) = f := by
    simp only [l, Category.assoc, NonzeroProjectiveLine.productFromInfinity,
      AlgebraicGeometry.Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left, pullback.lift_fst]
  have hlz : l ≫ Spec.map (CommRingCat.ofHom
      (NonzeroProjectiveLine.productFromZ K b)) = g := by
    simp only [l, Category.assoc, NonzeroProjectiveLine.productFromZ,
      AlgebraicGeometry.Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right, pullback.lift_snd]
  let p := (Spec.preimage l).hom
  have hpi : p.comp (NonzeroProjectiveLine.productFromInfinity K b) =
      h.comp (ProjectiveZeroFiber.familyInfinityEquiv K b).toRingHom := by
    have he := hli
    rw [← Spec.map_preimage l, ← Spec.map_comp] at he
    dsimp only [f] at he
    rw [← Spec.map_comp] at he
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective he)
  have hpz : p.comp (NonzeroProjectiveLine.productFromZ K b) =
      (a.comp (movingPlaneMap K d).toRingHom).comp
        (ProjectiveSmoothing.chartAffineEquiv K).toRingHom := by
    have he := hlz
    rw [← Spec.map_preimage l, ← Spec.map_comp] at he
    dsimp only [g] at he
    rw [← Spec.map_comp] at he
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective he)
  have he := congrArg p (NonzeroProjectiveLine.product_inverse_coordinates K b)
  rw [map_mul, map_one] at he
  have hi := RingHom.congr_fun hpi (ProjectiveZeroFiber.familyInfinityCoordinate K b 2)
  have hz := RingHom.congr_fun hpz
    (ProjectiveSmoothing.chartCoordinate K (ProjectiveNodeComponents.activeIndex b))
  simp only [RingHom.comp_apply] at hi hz
  rw [hi, hz] at he
  change h (ProjectiveZeroFiber.familyInfinityEquiv K b
    (ProjectiveZeroFiber.familyInfinityCoordinate K b 2)) *
      a (movingPlaneMap K d (ProjectiveSmoothing.chartAffineEquiv K
        (ProjectiveSmoothing.chartCoordinate K (ProjectiveNodeComponents.activeIndex b)))) = 1 at he
  rw [ProjectiveZeroFiber.familyInfinityEquiv_z] at he
  cases b
  · simpa only [ProjectiveNodeComponents.activeIndex, Bool.false_eq_true, ↓reduceIte,
      ProjectiveSmoothing.chartAffineEquiv_x, movingPlaneMap_x] using he
  · simpa only [ProjectiveNodeComponents.activeIndex, ↓reduceIte,
      ProjectiveSmoothing.chartAffineEquiv_y, movingPlaneMap_y] using he

abbrev markedBaseRing := Localization.Away (X - 1 : Polynomial K)

instance markedBaseRing_isDomain : IsDomain (markedBaseRing K) :=
  Localization.Away.isDomain (by simpa only [map_one] using Polynomial.X_sub_C_ne_zero (1 : K))

def markedParameter : markedBaseRing K := algebraMap (Polynomial K) (markedBaseRing K) X

theorem markedParameter_sub_one_unit : IsUnit (markedParameter K - 1) := by
  have h := IsLocalization.Away.algebraMap_isUnit
    (S := markedBaseRing K) (X - 1 : Polynomial K)
  simpa only [map_sub, map_one, markedParameter] using h

def markedInfinityKernelEquiv : Polynomial (markedBaseRing K) ≃ₗ[Polynomial (markedBaseRing K)]
    (RingHom.ker (evalRingHom (0 : markedBaseRing K)) ⊓
      RingHom.ker (evalRingHom (1 : markedBaseRing K)) ⊓
        RingHom.ker (reciprocalEvaluation (markedParameter K)) :
          Ideal (Polynomial (markedBaseRing K))) :=
  regularPrincipalEquiv _ (infinityNumerator_regular (markedParameter K)) ≪≫ₗ
    LinearEquiv.ofEq _ _ (infinity_joint_kernel _ (markedParameter_sub_one_unit K)).symm

theorem moving_false_ringMap : (movingPlaneMap K false).toRingHom =
    Polynomial.evalRingHom (1 : Polynomial K) := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro a
      simp [movingPlaneMap]
    · simp [movingPlaneMap]
  · simp [movingPlaneMap]

theorem moving_true_ringMap : (movingPlaneMap K true).toRingHom =
    Polynomial.mapRingHom (Polynomial.evalRingHom (1 : K)) := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro a
      simp [movingPlaneMap]
    · simp [movingPlaneMap]
  · simp [movingPlaneMap]

theorem moving_false_kernel : RingHom.ker (movingPlaneMap K false).toRingHom =
    Ideal.span {NodeAlgebra.outerY K - 1} := by
  rw [moving_false_ringMap, Polynomial.ker_evalRingHom]
  rfl

theorem moving_true_kernel : RingHom.ker (movingPlaneMap K true).toRingHom =
    Ideal.span {NodeAlgebra.innerX K - 1} := by
  rw [moving_true_ringMap, Polynomial.ker_mapRingHom, Polynomial.ker_evalRingHom,
    Ideal.map_span, Set.image_singleton]
  simp only [map_sub, map_one]
  rfl

def zNumerator : K[X][Y] :=
  NodeAlgebra.innerX K + NodeAlgebra.outerY K -
    NodeSmoothing.parameterMap K X - 1

theorem zNumerator_factor : zNumerator K =
    -(NodeAlgebra.innerX K - 1) * (NodeAlgebra.outerY K - 1) := by
  rw [zNumerator, NodeSmoothing.parameterMap_X]
  ring

theorem zNumerator_moving (b : Bool) : movingPlaneMap K b (zNumerator K) = 0 := by
  rw [zNumerator_factor]
  simp only [map_mul, map_neg, map_sub, map_one, movingPlaneMap_x, movingPlaneMap_y]
  cases b <;> simp

theorem zNumerator_ne_zero : zNumerator K ≠ 0 := by
  rw [zNumerator_factor]
  apply mul_ne_zero
  · apply neg_ne_zero.mpr
    simpa only [NodeAlgebra.innerX, map_sub, map_one, map_zero] using
      (Polynomial.C_injective.ne (Polynomial.X_sub_C_ne_zero (1 : K)))
  · exact Polynomial.X_sub_C_ne_zero 1

theorem zNumerator_regular : IsRegular (zNumerator K) :=
  IsRegular.of_ne_zero (zNumerator_ne_zero K)

/-- The actual Z-chart over the original normal marked base localizes xy−1. -/
abbrev markedZRing := Localization.Away (NodeSmoothing.parameterMap K X - 1)

theorem moving_denominator (b : Bool) :
    movingPlaneMap K b (NodeSmoothing.parameterMap K X - 1) = X - 1 := by
  have h := congrArg (fun f : Polynomial K →ₐ[K] Polynomial K => f X)
    (movingPlaneMap_parameter K b)
  simpa only [AlgHom.comp_apply, AlgHom.id_apply, map_sub, map_one] using
    congrArg (fun r : Polynomial K => r - 1) h

/-- The original moving evaluations with precisely the original U denominators inverted. -/
def markedMovingMap (b : Bool) : markedZRing K →+* markedBaseRing K :=
  IsLocalization.map (markedBaseRing K) (M := Submonoid.powers
    (NodeSmoothing.parameterMap K X - 1)) (T := Submonoid.powers (X - 1 : Polynomial K))
    (movingPlaneMap K b).toRingHom (by
    rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers]
    change Submonoid.powers (movingPlaneMap K b (NodeSmoothing.parameterMap K X - 1)) ≤ _
    rw [moving_denominator])

theorem markedMovingMap_algebraMap (b : Bool) :
    (markedMovingMap K b).comp (algebraMap K[X][Y] (markedZRing K)) =
      (algebraMap (Polynomial K) (markedBaseRing K)).comp (movingPlaneMap K b).toRingHom :=
  IsLocalization.map_comp _

theorem markedMovingMap_kernel (b : Bool) :
    RingHom.ker (markedMovingMap K b) =
      (RingHom.ker (movingPlaneMap K b).toRingHom).map
        (algebraMap K[X][Y] (markedZRing K)) := by
  exact IsLocalization.ker_map (markedBaseRing K) (movingPlaneMap K b).toRingHom (by
    rw [Submonoid.map_powers]
    change Submonoid.powers (movingPlaneMap K b (NodeSmoothing.parameterMap K X - 1)) = _
    rw [moving_denominator])

theorem moving_z_localized_coprime :
    IsCoprime
      (algebraMap K[X][Y] (markedZRing K) (NodeAlgebra.innerX K - 1))
      (algebraMap K[X][Y] (markedZRing K) (NodeAlgebra.outerY K - 1)) := by
  let f := algebraMap K[X][Y] (markedZRing K)
  obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit
    (S := markedZRing K) (NodeSmoothing.parameterMap K X - 1)
  refine ⟨(↑u⁻¹ : markedZRing K) * f (NodeAlgebra.outerY K), ↑u⁻¹, ?_⟩
  have h : f (NodeAlgebra.outerY K) * f (NodeAlgebra.innerX K - 1) +
      f (NodeAlgebra.outerY K - 1) = (u : markedZRing K) := by
    have h0 : NodeAlgebra.outerY K * (NodeAlgebra.innerX K - 1) +
        (NodeAlgebra.outerY K - 1) = NodeSmoothing.parameterMap K X - 1 := by
      rw [NodeSmoothing.parameterMap_X]
      ring
    rw [hu]
    change _ = f (NodeSmoothing.parameterMap K X - 1)
    rw [← map_mul, ← map_add, h0]
  calc
    _ = (↑u⁻¹ : markedZRing K) *
        (f (NodeAlgebra.outerY K) * f (NodeAlgebra.innerX K - 1) +
          f (NodeAlgebra.outerY K - 1)) := by ring
    _ = 1 := by rw [h, Units.inv_mul]

/-- Intersection, rather than an assumed product, of the two ORIGINAL moving-section kernels. -/
theorem moving_z_localized_kernel :
    (RingHom.ker (movingPlaneMap K false).toRingHom ⊓
      RingHom.ker (movingPlaneMap K true).toRingHom).map
        (algebraMap K[X][Y] (markedZRing K)) =
      Ideal.span {algebraMap K[X][Y] (markedZRing K) (zNumerator K)} := by
  rw [IsLocalization.map_inf (Submonoid.powers (NodeSmoothing.parameterMap K X - 1)),
    moving_false_kernel, moving_true_kernel, Ideal.map_span, Ideal.map_span,
    Set.image_singleton, Set.image_singleton]
  rw [← Ideal.mul_eq_inf_of_isCoprime
    ((Ideal.isCoprime_span_singleton_iff _ _).mpr (moving_z_localized_coprime K).symm),
    Ideal.span_singleton_mul_span_singleton]
  rw [zNumerator_factor, map_mul, map_neg, neg_mul, Ideal.span_singleton_neg,
    mul_comm]

theorem markedMovingMap_joint_kernel :
    RingHom.ker (markedMovingMap K false) ⊓ RingHom.ker (markedMovingMap K true) =
      Ideal.span {algebraMap K[X][Y] (markedZRing K) (zNumerator K)} := by
  rw [markedMovingMap_kernel, markedMovingMap_kernel,
    ← IsLocalization.map_inf (Submonoid.powers (NodeSmoothing.parameterMap K X - 1))]
  exact moving_z_localized_kernel K

theorem markedZ_numerator_regular :
    IsRegular (algebraMap K[X][Y] (markedZRing K) (zNumerator K)) := by
  have h := (IsSMulRegular.of_isLocalization (markedZRing K)
    (Submonoid.powers (NodeSmoothing.parameterMap K X - 1))
    (zNumerator_regular K).left.isSMulRegular).isLeftRegular
  exact ⟨h, h.right_of_commute (fun _ => Commute.all _ _)⟩

/-- No local-freeness input: this is the actual joint kernel of the two localized evaluations. -/
def markedZKernelEquiv : markedZRing K ≃ₗ[markedZRing K]
    (RingHom.ker (markedMovingMap K false) ⊓ RingHom.ker (markedMovingMap K true) :
      Ideal (markedZRing K)) :=
  regularPrincipalEquiv _ (markedZ_numerator_regular K) ≪≫ₗ
    LinearEquiv.ofEq _ _ (markedMovingMap_joint_kernel K).symm

@[simp] theorem markedZKernelEquiv_apply (r : markedZRing K) :
    (markedZKernelEquiv K r : markedZRing K) =
      r * algebraMap K[X][Y] (markedZRing K) (zNumerator K) := rfl

/-- Both original infinity charts have the SAME quadratic homogeneous numerator,
computed through their genuine chart equivalences. -/
theorem infinity_chart_numerator (b : Bool) :
    ProjectiveMarkedSmoothing.infinityCoordinates K b 2 *
      (ProjectiveMarkedSmoothing.infinityCoordinates K b 0 +
        ProjectiveMarkedSmoothing.infinityCoordinates K b 1 -
          (C (X : Polynomial K) + 1) *
            ProjectiveMarkedSmoothing.infinityCoordinates K b 2) =
      infinityNumerator (X : Polynomial K) := by
  cases b <;> dsimp [ProjectiveMarkedSmoothing.infinityCoordinates]
  all_goals convert infinityNumerator_homogeneous_chart (X : Polynomial K) using 1 <;> ring

/-- Specialization is recalculated in the actual field polynomial rings,
including c=0; regularity is not inferred by arbitrary base change. -/
theorem scalar_infinity_numerator_regular (c : K) : IsRegular (infinityNumerator c) :=
  infinityNumerator_regular c

theorem coefficientEvaluation_numerator (c : K) :
    NonzeroProjectiveLine.coefficientEvaluation K c (infinityNumerator (X : Polynomial K)) =
      infinityNumerator c := by
  change (infinityNumerator (X : Polynomial K)).map
    (Polynomial.aeval c : Polynomial K →ₐ[K] K).toRingHom = _
  rw [infinityNumerator_map]
  simp

theorem regular_of_injective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (a : R) (ha : IsRegular (f a)) : IsRegular a := by
  constructor
  · intro x y h
    apply hf
    apply ha.left
    simpa only [map_mul] using congrArg f h
  · intro x y h
    apply hf
    apply ha.right
    simpa only [map_mul] using congrArg f h

def scalarZNumerator (c : K) : Hyperbola.CoordinateRing K c :=
  Ideal.Quotient.mk (Hyperbola.equationIdeal K c)
    (NodeAlgebra.innerX K + NodeAlgebra.outerY K - C (C (c + 1)))

def scalarZeroNodeEquiv : Hyperbola.CoordinateRing K 0 ≃ₐ[K] NodeAlgebra.CoordinateRing K :=
  Ideal.quotientEquivAlgOfEq K (by
    simp [Hyperbola.equationIdeal, Hyperbola.equation, NodeAlgebra.nodeIdeal])

theorem scalarZeroNodeEquiv_numerator :
    scalarZeroNodeEquiv K (scalarZNumerator K 0) =
      NodeAlgebra.xClass K + NodeAlgebra.yClass K - 1 := by
  simp [scalarZeroNodeEquiv, scalarZNumerator, NodeAlgebra.xClass, NodeAlgebra.yClass,
    map_add, map_sub]

theorem scalarZNumerator_zero_regular : IsRegular (scalarZNumerator K 0) := by
  let f := (NodeBranchFinite.branchInclusion K).toRingHom.comp (scalarZeroNodeEquiv K).toRingHom
  apply regular_of_injective f
    ((NodeBranchFinite.branchInclusion_injective K).comp (scalarZeroNodeEquiv K).injective)
  have h : f (scalarZNumerator K 0) = ((X - 1 : Polynomial K), (X - 1 : Polynomial K)) := by
    change NodeBranchFinite.branchInclusion K
      (scalarZeroNodeEquiv K (scalarZNumerator K 0)) = _
    rw [scalarZeroNodeEquiv_numerator, map_sub, map_add,
      NodeBranchFinite.branchInclusion_x, NodeBranchFinite.branchInclusion_y, map_one]
    exact Prod.ext (by simp) (by simp)
  rw [h]
  exact (IsRegular.of_ne_zero (Polynomial.X_sub_C_ne_zero (1 : K))).prodMk
    (IsRegular.of_ne_zero (Polynomial.X_sub_C_ne_zero (1 : K)))

theorem scalarZNumerator_laurent (c : K) (hc : c ≠ 0) :
    Hyperbola.quotientLaurentEquiv K c hc (scalarZNumerator K c) =
      LaurentPolynomial.T 1 + LaurentPolynomial.C c * LaurentPolynomial.T (-1) -
        LaurentPolynomial.C (c + 1) := by
  have he : scalarZNumerator K c =
      Ideal.Quotient.mk (Hyperbola.equationIdeal K c) (NodeAlgebra.innerX K) +
      Ideal.Quotient.mk (Hyperbola.equationIdeal K c) (NodeAlgebra.outerY K) -
        algebraMap K (Hyperbola.CoordinateRing K c) (c + 1) := by
    rw [scalarZNumerator, map_sub, map_add]
    rfl
  rw [he, map_sub, map_add, Hyperbola.quotientLaurentEquiv_x,
    Hyperbola.quotientLaurentEquiv_y, (Hyperbola.quotientLaurentEquiv K c hc).commutes]
  rfl

theorem scalarZNumerator_nonzero_regular (c : K) (hc : c ≠ 0) :
    IsRegular (scalarZNumerator K c) := by
  let e := Hyperbola.quotientLaurentEquiv K c hc
  apply regular_of_injective e.toRingHom e.injective
  apply IsRegular.of_ne_zero
  change Hyperbola.quotientLaurentEquiv K c hc (scalarZNumerator K c) ≠ 0
  rw [scalarZNumerator_laurent]
  intro h
  have hh := congrArg (fun p : LaurentPolynomial K => p.coeff 1) h
  simp [← LaurentPolynomial.single_eq_C_mul_T] at hh
  have hz : (1 : LaurentPolynomial K).coeff 1 = 0 := by
    change (LaurentPolynomial.T 0 : LaurentPolynomial K).coeff 1 = 0
    simp only [LaurentPolynomial.T_apply, show (0 : ℤ) ≠ 1 by decide, ↓reduceIte]
  simp [hz] at hh

/-- Every field specialization, including the nodal fibre, is checked independently. -/
theorem scalarZNumerator_regular (c : K) : IsRegular (scalarZNumerator K c) := by
  by_cases hc : c = 0
  · subst c
    exact scalarZNumerator_zero_regular K
  · exact scalarZNumerator_nonzero_regular K c hc

end WP.Geometry.OriginalMarkedCartier
