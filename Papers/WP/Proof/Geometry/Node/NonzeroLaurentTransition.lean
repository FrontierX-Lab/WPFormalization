import Papers.WP.Proof.Geometry.Node.NonzeroTwoChartCover

/-! Coordinate calculations for the actual Laurent overlap maps. The maps are
those uniquely induced by the unchanged categorical fibre and its chart maps. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.NonzeroProjectiveLine
open Polynomial AlgebraicGeometry HomogeneousLocalization CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.ProjectiveZeroFiber WP.Geometry.ProjectiveSmoothing
  WP.Geometry.ProjectiveScalarFibre WP.Geometry.NonzeroProjectiveLine
section GeneralFractions
variable {A : Type*} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g : A}

theorem degreeOne_inverse_fractions (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) :
    awayMap 𝒜 hg rfl (Away.mk 𝒜 hf 1 g (by simpa using hg)) *
      awayMap 𝒜 hf (mul_comm f g) (Away.mk 𝒜 hg 1 f (by simpa using hf)) = 1 := by
  apply HomogeneousLocalization.val_injective
  simp only [awayMap_mk, val_mul, Away.val_mk, val_one, pow_one, Localization.mk_mul]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, mul_one, Submonoid.coe_mul]
  ring
end GeneralFractions

variable (K : Type*) [Field K] (c : K) (hc : c ≠ 0)

def overlapRingMap (b : Bool) : Polynomial K →+* LaurentPolynomial K :=
  (Spec.preimage (laurentToPolynomial K c hc b)).hom

@[reassoc] theorem overlapRingMap_Spec (b : Bool) :
    Spec.map (CommRingCat.ofHom (overlapRingMap K c hc b)) = laurentToPolynomial K c hc b :=
  Spec.map_preimage _

@[reassoc] theorem laurentToPolynomial_ground (b : Bool) :
    laurentToPolynomial K c hc b ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) =
        Spec.map (CommRingCat.ofHom (algebraMap K (LaurentPolynomial K))) := by
  rw [← polynomialChart_ground K c b, ← Category.assoc,
    laurentToPolynomial_chart, laurentChart_ground]

theorem overlapRingMap_C (b : Bool) (a : K) : overlapRingMap K c hc b (C a) =
    LaurentPolynomial.C a := by
  have h := laurentToPolynomial_ground K c hc b
  rw [← overlapRingMap_Spec K c hc b, ← Spec.map_comp] at h
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) a

abbrev productChartRing (b : Bool) := Away (ProjectiveSmoothing.grading K)
  (ProjectiveSmoothing.variableClass K (ProjectiveNodeComponents.activeIndex b) *
    ProjectiveSmoothing.variableClass K 2)

def productFromInfinity (b : Bool) : ProjectiveZeroFiber.FamilyChartRing K
    (ProjectiveNodeComponents.activeIndex b) →+* productChartRing K b :=
  awayMap (ProjectiveSmoothing.grading K)
    (ProjectiveSmoothing.variableClass_degree_one K 2) rfl

def productFromZ (b : Bool) : ProjectiveSmoothing.ChartRing K →+* productChartRing K b :=
  awayMap (ProjectiveSmoothing.grading K)
    (ProjectiveSmoothing.variableClass_degree_one K (ProjectiveNodeComponents.activeIndex b))
      (mul_comm _ _)

/-- The coordinate fractions Z/X and X/Z (or Z/Y and Y/Z) multiply to one
in the genuine degree-zero homogeneous localization at XZ (or YZ). -/
theorem product_inverse_coordinates (b : Bool) : productFromInfinity K b
    (ProjectiveZeroFiber.familyInfinityCoordinate K b 2) *
      productFromZ K b (ProjectiveSmoothing.chartCoordinate K
        (ProjectiveNodeComponents.activeIndex b)) = 1 := by
  exact degreeOne_inverse_fractions (ProjectiveSmoothing.grading K)
    (ProjectiveSmoothing.variableClass_degree_one K (ProjectiveNodeComponents.activeIndex b))
    (ProjectiveSmoothing.variableClass_degree_one K 2)

def infinityAwayLift (b : Bool) : Spec (CommRingCat.of (LaurentPolynomial K)) ⟶
    Spec (CommRingCat.of (ProjectiveZeroFiber.FamilyChartRing K
      (ProjectiveNodeComponents.activeIndex b))) :=
  laurentToPolynomial K c hc b ≫ Spec.map (CommRingCat.ofHom (coefficientEvaluation K c)) ≫
    Spec.map (CommRingCat.ofHom (ProjectiveZeroFiber.familyInfinityEquiv K b).toRingHom)

def zAwayLift : Spec (CommRingCat.of (LaurentPolynomial K)) ⟶
    Spec (CommRingCat.of (ProjectiveSmoothing.ChartRing K)) :=
  Spec.map (CommRingCat.ofHom (NodeFibreAt.planeLaurentHom K c hc).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (ProjectiveSmoothing.chartAffineEquiv K).toRingHom)

theorem awayLifts_square (b : Bool) : infinityAwayLift K c hc b ≫
    Proj.awayι (ProjectiveSmoothing.grading K)
      (ProjectiveSmoothing.variableClass K (ProjectiveNodeComponents.activeIndex b))
      (ProjectiveSmoothing.variableClass_degree_one K _) Nat.zero_lt_one =
    zAwayLift K c hc ≫ Proj.awayι (ProjectiveSmoothing.grading K)
      (ProjectiveSmoothing.variableClass K 2)
      (ProjectiveSmoothing.variableClass_degree_one K 2) Nat.zero_lt_one := by
  change laurentToPolynomial K c hc b ≫
    (Spec.map (CommRingCat.ofHom (coefficientEvaluation K c)) ≫
      ProjectiveZeroFiber.familyInfinityEmbedding K b) =
    Spec.map (CommRingCat.ofHom (NodeFibreAt.planeLaurentHom K c hc).toRingHom) ≫
      ProjectiveZeroFiber.familyZEmbedding K
  rw [← polynomialChart_total, ← Category.assoc,
    laurentToPolynomial_chart, laurentChart_total]

def productLift (b : Bool) : Spec (CommRingCat.of (LaurentPolynomial K)) ⟶
    Spec (CommRingCat.of (productChartRing K b)) :=
  pullback.lift (infinityAwayLift K c hc b) (zAwayLift K c hc) (awayLifts_square K c hc b) ≫
    (Proj.pullbackAwayιIso (ProjectiveSmoothing.grading K)
      (ProjectiveSmoothing.variableClass_degree_one K (ProjectiveNodeComponents.activeIndex b))
      Nat.zero_lt_one (ProjectiveSmoothing.variableClass_degree_one K 2) Nat.zero_lt_one rfl).hom

@[reassoc] theorem productLift_infinity (b : Bool) : productLift K c hc b ≫
    Spec.map (CommRingCat.ofHom (productFromInfinity K b)) = infinityAwayLift K c hc b := by
  simp only [productLift, Category.assoc, productFromInfinity,
    Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left, pullback.lift_fst]

@[reassoc] theorem productLift_z (b : Bool) : productLift K c hc b ≫
    Spec.map (CommRingCat.ofHom (productFromZ K b)) = zAwayLift K c hc := by
  simp only [productLift, Category.assoc, productFromZ,
    Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right, pullback.lift_snd]

def productRingMap (b : Bool) : productChartRing K b →+* LaurentPolynomial K :=
  (Spec.preimage (productLift K c hc b)).hom

theorem productRingMap_infinity (b : Bool) (a : ProjectiveZeroFiber.FamilyChartRing K
    (ProjectiveNodeComponents.activeIndex b)) : productRingMap K c hc b
      (productFromInfinity K b a) = overlapRingMap K c hc b
        (coefficientEvaluation K c (ProjectiveZeroFiber.familyInfinityEquiv K b a)) := by
  have h := productLift_infinity K c hc b
  rw [← Spec.map_preimage (productLift K c hc b), infinityAwayLift,
    ← overlapRingMap_Spec K c hc b, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp] at h
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) a

theorem productRingMap_z (b : Bool) (a : ProjectiveSmoothing.ChartRing K) :
    productRingMap K c hc b (productFromZ K b a) =
      NodeFibreAt.planeLaurentHom K c hc (ProjectiveSmoothing.chartAffineEquiv K a) := by
  have h := productLift_z K c hc b
  rw [← Spec.map_preimage (productLift K c hc b), zAwayLift,
    ← Spec.map_comp, ← Spec.map_comp] at h
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) a

theorem overlap_coordinate_inverse (b : Bool) : overlapRingMap K c hc b X *
    laurentCoordinates K c (ProjectiveNodeComponents.activeIndex b) = 1 := by
  have h := congrArg (productRingMap K c hc b) (product_inverse_coordinates K b)
  rw [map_mul, map_one, productRingMap_infinity, productRingMap_z,
    ProjectiveZeroFiber.familyInfinityEquiv_z] at h
  have hx : coefficientEvaluation K c (X : Polynomial (Polynomial K)) = X := by
    change Polynomial.map _ X = X
    exact Polynomial.map_X _
  rw [hx] at h
  change overlapRingMap K c hc b X *
    NodeFibreAt.planeLaurentHom K c hc (ProjectiveSmoothing.chartAffineEquiv K
      (ProjectiveSmoothing.chartCoordinate K (ProjectiveNodeComponents.activeIndex b))) = 1 at h
  cases b
  · simpa [ProjectiveNodeComponents.activeIndex, laurentCoordinates] using h
  · simpa [ProjectiveNodeComponents.activeIndex, laurentCoordinates] using h

@[simp] theorem overlapRingMap_X_false : overlapRingMap K c hc false X =
    LaurentPolynomial.T (-1) := by
  have h := overlap_coordinate_inverse K c hc false
  change overlapRingMap K c hc false X * LaurentPolynomial.T 1 = 1 at h
  calc
    _ = overlapRingMap K c hc false X *
        (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) := by
      rw [← LaurentPolynomial.T_add, show (1 : ℤ) + -1 = 0 from rfl,
        LaurentPolynomial.T_zero, mul_one]
    _ = _ := by rw [← mul_assoc, h, one_mul]

@[simp] theorem overlapRingMap_X_true : overlapRingMap K c hc true X =
    LaurentPolynomial.C c⁻¹ * LaurentPolynomial.T 1 := by
  have h := overlap_coordinate_inverse K c hc true
  change overlapRingMap K c hc true X *
    (LaurentPolynomial.C c * LaurentPolynomial.T (-1)) = 1 at h
  have hu : (LaurentPolynomial.C c * LaurentPolynomial.T (-1)) *
      (LaurentPolynomial.C c⁻¹ * LaurentPolynomial.T 1) = (1 : LaurentPolynomial K) := by
    calc
      _ = (LaurentPolynomial.C c * LaurentPolynomial.C c⁻¹) *
        (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) := by ring
      _ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hc, map_one, one_mul,
          ← LaurentPolynomial.T_add, show (-1 : ℤ) + 1 = 0 from rfl,
          LaurentPolynomial.T_zero]
  calc
    _ = overlapRingMap K c hc true X * ((LaurentPolynomial.C c * LaurentPolynomial.T (-1)) *
        (LaurentPolynomial.C c⁻¹ * LaurentPolynomial.T 1)) := by rw [hu, mul_one]
    _ = _ := by rw [← mul_assoc, h, one_mul]

def overlapValue (b : Bool) : LaurentPolynomial K :=
  if b then LaurentPolynomial.C c⁻¹ * LaurentPolynomial.T 1 else LaurentPolynomial.T (-1)

theorem overlapRingMap_eq_aeval (b : Bool) : overlapRingMap K c hc b =
    (Polynomial.aeval (overlapValue K c b) : Polynomial K →ₐ[K] LaurentPolynomial K).toRingHom := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    change overlapRingMap K c hc b (C a) = _
    rw [overlapRingMap_C]
    exact (Polynomial.aeval (overlapValue K c b) : Polynomial K →ₐ[K]
      LaurentPolynomial K).commutes a |>.symm
  · change overlapRingMap K c hc b X = _
    change overlapRingMap K c hc b X = Polynomial.aeval (overlapValue K c b) X
    rw [Polynomial.aeval_X]
    cases b
    · exact overlapRingMap_X_false K c hc
    · exact overlapRingMap_X_true K c hc

@[reassoc] theorem laurentToPolynomial_eq (b : Bool) : laurentToPolynomial K c hc b =
    Spec.map (CommRingCat.ofHom (Polynomial.aeval (overlapValue K c b) :
      Polynomial K →ₐ[K] LaurentPolynomial K).toRingHom) := by
  rw [← overlapRingMap_Spec, overlapRingMap_eq_aeval]

/-- The actual transition of the two polynomial chart coordinates is uv=1/c. -/
theorem actual_overlap_transition : overlapRingMap K c hc false X *
    overlapRingMap K c hc true X = LaurentPolynomial.C c⁻¹ := by
  rw [overlapRingMap_X_false, overlapRingMap_X_true]
  calc
    _ = LaurentPolynomial.C c⁻¹ * (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) := by ring
    _ = _ := by
      rw [← LaurentPolynomial.T_add, show (-1 : ℤ) + 1 = 0 from rfl,
        LaurentPolynomial.T_zero, mul_one]

end WP.Geometry.NonzeroProjectiveLine
