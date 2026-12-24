import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeAdjunctionComparison

/-! The native relative adjunction lines on two actual common étale node
charts agree, including when the charts have different étale coefficient bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

open Algebra KaehlerDifferential TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable (R C B : Type) [CommRing R] [CommRing C] [CommRing B]
  [Algebra R C] [Algebra C B] [Algebra R B] [IsScalarTower R C B]
  [Algebra.FormallyEtale R C]

/-- Changing an actual relative coefficient base étale does not alter the
relative Kähler module on the common affine scheme. -/
def actualEtaleCoefficientDifferentialIso : Ω[B⁄R] ≃ₗ[B] Ω[B⁄C] := by
  let := Algebra.FormallyEtale.subsingleton_kaehlerDifferential (R := R) (A := C)
  refine LinearEquiv.ofBijective (KaehlerDifferential.map R C B B)
    ⟨?_, KaehlerDifferential.map_surjective R C B⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, rfl⟩ := (KaehlerDifferential.exact_mapBaseChange_map R C B x).mp hx
  rw [Subsingleton.elim z 0, map_zero]

/-- Coefficient étale readout on the actual universal differential. -/
theorem actualEtaleCoefficientDifferentialIso_D (x : B) :
    actualEtaleCoefficientDifferentialIso R C B (KaehlerDifferential.D R B x) =
      KaehlerDifferential.D C B x :=
  KaehlerDifferential.map_D R C B B x

private abbrev A (C : Type) [CommRing C] (a : C) := NodeTensor.CoordinateRing C a
private abbrev E (C : Type) [CommRing C] (a : C) := actualUniversalNodeNativeAdjunction C a

local instance etaleNodeOverlapRing (C : Type) [CommRing C] (a : C) : CommRing (A C a) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing C a))

variable (a : C) [Algebra (A C a) B] [IsScalarTower C (A C a) B] [Algebra.Etale (A C a) B]

/-- The actual free coordinate projection with the original ground retained. -/
def actualEtaleNodeGroundDifferentialProjection : (Fin 2 → B) →ₗ[B] Ω[B⁄R] :=
  (actualEtaleCoefficientDifferentialIso R C B).symm.toLinearMap.comp
    (actualEtaleNodeDifferentialProjection C a B)

/-- The grounded coordinate projection still generates the original relative differentials. -/
theorem actualEtaleNodeGroundDifferentialProjection_surjective : Function.Surjective (actualEtaleNodeGroundDifferentialProjection R C B a) :=
  (actualEtaleCoefficientDifferentialIso R C B).symm.surjective.comp
    (actualEtaleNodeDifferentialProjection_surjective C a B)

private theorem projGround_ker : (actualEtaleNodeGroundDifferentialProjection R C B a).ker =
    LinearMap.range (LinearMap.toSpanSingleton B (Fin 2 → B) (actualEtaleNodeDifferentialRelation C a B)) := by
  rw [← actualEtaleNodeDifferentialProjection_ker C a B]
  ext z
  change (actualEtaleCoefficientDifferentialIso R C B).symm (actualEtaleNodeDifferentialProjection C a B z) = 0 ↔
    actualEtaleNodeDifferentialProjection C a B z = 0
  exact map_eq_zero_iff _ (actualEtaleCoefficientDifferentialIso R C B).symm.injective

/-- The actual fundamental relative differential on this chart, with the
original coefficient base of the family retained. -/
def actualEtaleNodeGroundFundamentalDifferential :
    letI := actualUniversalNodeNativeAdjunctionModule C a
    Ω[B⁄R] →ₗ[B] B ⊗[A C a] E C a := by
  letI := actualUniversalNodeNativeAdjunctionModule C a
  exact (actualEtaleNodeFundamentalDifferential C a B).comp (actualEtaleCoefficientDifferentialIso R C B).toLinearMap

private theorem groundWedge (x : Fin 2 → B) :
    letI := actualUniversalNodeNativeAdjunctionModule C a
    actualEtaleNodeGroundFundamentalDifferential R C B a (actualEtaleNodeGroundDifferentialProjection R C B a x) =
      actualEtaleNodeAdjunctionFrame C a B (rankTwoWedge x (actualEtaleNodeDifferentialRelation C a B)) := by
  let := actualUniversalNodeNativeAdjunctionModule C a
  unfold actualEtaleNodeGroundFundamentalDifferential actualEtaleNodeGroundDifferentialProjection
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact actualEtaleNodeFundamentalDifferential_wedge (B := B) (C := C) (a := a) x

/-- The actual projection on the original ground reads the ordered
coordinate derivations on the overlap. -/
theorem actualEtaleNodeGroundDifferentialProjection_basis (i : Fin 2) :
    actualEtaleNodeGroundDifferentialProjection R C B a (Pi.basisFun B (Fin 2) i) =
      KaehlerDifferential.D R B (algebraMap (A C a) B (actualNodeOrderedCoordinate C a i)) := by
  apply (actualEtaleCoefficientDifferentialIso R C B).injective
  change actualEtaleCoefficientDifferentialIso R C B
    ((actualEtaleCoefficientDifferentialIso R C B).symm
      (actualEtaleNodeDifferentialProjection C a B (Pi.basisFun B (Fin 2) i))) = _
  rw [LinearEquiv.apply_symm_apply, actualEtaleCoefficientDifferentialIso_D, actualEtaleNodeDifferentialProjection_basis]

/-- The actual grounded fundamental differential on an original affine node coordinate. -/
theorem actualEtaleNodeGroundFundamentalDifferential_D (z : A C a) :
    letI := actualUniversalNodeNativeAdjunctionModule C a
    actualEtaleNodeGroundFundamentalDifferential R C B a
      (KaehlerDifferential.D R B (algebraMap (A C a) B z)) =
      (1 : B) ⊗ₜ[A C a] actualNodeFundamentalDifferential C a (KaehlerDifferential.D C (A C a) z) := by
  let := actualUniversalNodeNativeAdjunctionModule C a
  rw [actualEtaleNodeGroundFundamentalDifferential, LinearMap.comp_apply, LinearEquiv.coe_coe,
    actualEtaleCoefficientDifferentialIso_D, actualEtaleNodeFundamentalDifferential_D]

variable (D : Type) [CommRing D] [Algebra R D] [Algebra D B] [IsScalarTower R D B]
  [Algebra.FormallyEtale R D] (b : D) [Algebra (A D b) B] [IsScalarTower D (A D b) B]
  [Algebra.Etale (A D b) B]

/-- The native adjunction modules on the same actual affine étale overlap
have a unique comparison carrying the two original fundamental maps. -/
theorem existsUnique_actualEtaleNodeGroundAdjunctionComparison :
    letI := actualUniversalNodeNativeAdjunctionModule C a
    letI := actualUniversalNodeNativeAdjunctionModule D b
    ∃! e : B ⊗[A C a] E C a ≃ₗ[B] B ⊗[A D b] E D b,
      e.toLinearMap.comp (actualEtaleNodeGroundFundamentalDifferential R C B a) =
        actualEtaleNodeGroundFundamentalDifferential R D B b := by
  let := actualUniversalNodeNativeAdjunctionModule C a
  let := actualUniversalNodeNativeAdjunctionModule D b
  let p := actualEtaleNodeGroundDifferentialProjection R C B a
  let q := actualEtaleNodeGroundDifferentialProjection R D B b
  let v := actualEtaleNodeDifferentialRelation C a B
  let w := actualEtaleNodeDifferentialRelation D b B
  obtain ⟨u, hu⟩ := exists_wedgeComparisonUnit_of_commonCokernel p q
    (actualEtaleNodeGroundDifferentialProjection_surjective R C B a) (actualEtaleNodeGroundDifferentialProjection_surjective R D B b) v w
    (actualEtaleNodeDifferentialRelation_injective C a B) (actualEtaleNodeDifferentialRelation_injective D b B)
    (projGround_ker R C B a) (projGround_ker R D B b)
  let left := actualEtaleNodeAdjunctionFrame C a B
  let right := actualEtaleNodeAdjunctionFrame D b B
  let e := left.symm ≪≫ₗ LinearEquiv.smulOfUnit (M := B) u ≪≫ₗ right
  let f₀ := actualEtaleNodeGroundFundamentalDifferential R C B a
  let f₁ := actualEtaleNodeGroundFundamentalDifferential R D B b
  have he (z : B) : e (left z) = right ((u : B) * z) := by
    change right (LinearEquiv.smulOfUnit (M := B) u (left.symm (left z))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have h : e.toLinearMap.comp f₀ = f₁ := by
    apply LinearMap.ext
    intro z
    obtain ⟨x, hx⟩ := actualEtaleNodeGroundDifferentialProjection_surjective R C B a z
    obtain ⟨y, hy⟩ := actualEtaleNodeGroundDifferentialProjection_surjective R D B b z
    change e (f₀ z) = f₁ z
    have h₀ : f₀ (p x) = left (rankTwoWedge x v) := groundWedge R C B a x
    have h₁ : f₁ (q y) = right (rankTwoWedge y w) := groundWedge R D B b y
    calc
      _ = e (left (rankTwoWedge x v)) := congrArg e ((congrArg f₀ hx).symm.trans h₀)
      _ = right ((u : B) * rankTwoWedge x v) := he _
      _ = right (rankTwoWedge y w) := congrArg right (hu x y (hx.trans hy.symm)).symm
      _ = f₁ z := h₁.symm.trans (congrArg f₁ hy)
  refine ⟨e, h, fun e' he' => ?_⟩
  apply LinearEquiv.toLinearMap_injective
  refine actualEtaleNodeAdjunctionComparison_unique C a B right e'.toLinearMap e.toLinearMap ?_
  apply LinearMap.ext
  intro z
  obtain ⟨z₀, rfl⟩ := (actualEtaleCoefficientDifferentialIso R C B).surjective z
  exact DFunLike.congr_fun (he'.trans h.symm) z₀

end WP.AlgebraicGeometry.UniversalSmoothing
