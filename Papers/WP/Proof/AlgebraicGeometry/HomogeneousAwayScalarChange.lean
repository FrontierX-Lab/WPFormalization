import Papers.WP.Proof.AlgebraicGeometry.HomogeneousAwayDirectLimit
import Mathlib.LinearAlgebra.TensorProduct.DirectLimit
import Mathlib.RingTheory.TensorProduct.Maps

/-! Scalar change of a projective affine chart from scalar change in every homogeneous degree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct HomogeneousLocalization
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R S A B : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing A] [Algebra R A] [CommRing B] [Algebra S B] [Algebra R B] [IsScalarTower R S B]
  (G : ℕ → Submodule R A) [GradedAlgebra G]
  (H : ℕ → Submodule S B) [GradedAlgebra H]
  (f : G →+*ᵍ H) {a : A}

private abbrev changedGrading := fun n => (H n).restrictScalars R

local instance changedGradingGradedAlgebra : GradedAlgebra (changedGrading (R := R) H) := inferInstance

private abbrev changedGradedMap : G →+*ᵍ changedGrading (R := R) H where
  __ := f.toRingHom
  map_mem {_} {_} h := f.map_mem h

local instance originalAwayCoefficientAlgebra : Algebra R (Away G a) :=
  ((fromZeroRingHom G _).comp (algebraMap R (G 0))).toAlgebra
local instance changedAwayCoefficientAlgebra : Algebra R (Away (changedGrading (R := R) H) (f a)) :=
  ((fromZeroRingHom (changedGrading (R := R) H) _).comp (algebraMap R (changedGrading (R := R) H 0))).toAlgebra

local instance changedAwayCoefficientAlgebraS : Algebra S (Away (changedGrading (R := R) H) (f a)) :=
  ((fromZeroRingHom (changedGrading (R := R) H) _).comp (algebraMap S (H 0))).toAlgebra

private abbrev actualChangedAway := Away H (f a)

local instance actualChangedAwayCoefficientAlgebraS : Algebra S (Away H (f a)) :=
  ((fromZeroRingHom H _).comp (algebraMap S (H 0))).toAlgebra

section HomogeneousDegree

variable {d : ℕ} (ha : a ∈ G d)

private abbrev degreeChangedDenominator_mem : f a ∈ changedGrading (R := R) H d := f.map_mem ha

private abbrev DegreeW (_ha : a ∈ G d) := Away G a
private abbrev DegreeW' (_ha : a ∈ G d) := Away (changedGrading (R := R) H) (f a)

variable (e : ∀ n, S ⊗[R] G n ≃ₗ[S] H n)
  (he : ∀ (n : ℕ) (s : S) (x : G n), (e n (s ⊗ₜ[R] x)).val = s • f x.val)

private abbrev componentEquivalence (n : ℕ) : S ⊗[R] G n ≃ₗ[R] changedGrading (R := R) H n :=
  (e n).restrictScalars R

include he

private theorem degreeEquivalence_commutes (i j : ℕ) (h : i ≤ j) :
    (componentEquivalence G H e (homogeneousAwayDegree d j)).toLinearMap.comp ((homogeneousAwayTransitionOfDegree G ha i j h).lTensor S) =
      (homogeneousAwayTransitionOfDegree (changedGrading (R := R) H) (degreeChangedDenominator_mem G H f ha) i j h).comp
        (componentEquivalence G H e (homogeneousAwayDegree d i)).toLinearMap := by
  apply TensorProduct.ext
  apply LinearMap.ext₂
  intro s x
  apply Subtype.ext
  change (e (homogeneousAwayDegree d j) (s ⊗ₜ[R] homogeneousAwayTransitionOfDegree G ha i j h x)).val =
    (e (homogeneousAwayDegree d i) (s ⊗ₜ[R] x)).val * (f a) ^ (j - i)
  rw [he, he]
  change s • f (x.val * a ^ (j - i)) = (s • f x.val) * (f a) ^ (j - i)
  rw [map_mul, map_pow, smul_mul_assoc]

private def scalarChangeLinearEquiv : S ⊗[R] DegreeW G ha ≃ₗ[R] DegreeW' G H f ha :=
  (TensorProduct.congr (LinearEquiv.refl R S) (homogeneousAwayDirectLimitEquivOfDegree G ha).symm).trans
    ((TensorProduct.directLimitRight (homogeneousAwayTransitionOfDegree G ha) S).trans
      ((Module.DirectLimit.congr (fun n => componentEquivalence G H e (homogeneousAwayDegree d n)) (degreeEquivalence_commutes G H f ha e he)).trans
        (homogeneousAwayDirectLimitEquivOfDegree (changedGrading (R := R) H) (degreeChangedDenominator_mem G H f ha))))

private theorem scalarChangeLinearEquiv_numerator (n : ℕ) (s : S) (x : G (homogeneousAwayDegree d n)) :
    scalarChangeLinearEquiv G H f ha e he (s ⊗ₜ[R] homogeneousAwayNumeratorOfDegree G ha n x) =
      homogeneousAwayNumeratorOfDegree (changedGrading (R := R) H) (degreeChangedDenominator_mem G H f ha) n (componentEquivalence G H e (homogeneousAwayDegree d n) (s ⊗ₜ[R] x)) := by
  rw [← homogeneousAwayDirectLimitEquivOfDegree_of, scalarChangeLinearEquiv, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.trans_apply, TensorProduct.directLimitRight_tmul_of, LinearEquiv.trans_apply,
    Module.DirectLimit.congr_apply_of, homogeneousAwayDirectLimitEquivOfDegree_of]

/-- The homogeneous chart ring changes as a module along all compatible changes of its coefficients. -/
def homogeneousAwayScalarChangeOfDegreeLinearEquiv : S ⊗[R] DegreeW G ha ≃ₗ[R] DegreeW' G H f ha :=
  scalarChangeLinearEquiv G H f ha e he

/-- The scalar change transports a homogeneous fraction through its numerator and its denominator. -/
theorem homogeneousAwayScalarChangeOfDegreeLinearEquiv_numerator (n : ℕ) (s : S) (x : G (homogeneousAwayDegree d n)) :
    homogeneousAwayScalarChangeOfDegreeLinearEquiv G H f ha e he (s ⊗ₜ[R] homogeneousAwayNumeratorOfDegree G ha n x) =
      homogeneousAwayNumeratorOfDegree (changedGrading (R := R) H) (degreeChangedDenominator_mem G H f ha) n (componentEquivalence G H e (homogeneousAwayDegree d n) (s ⊗ₜ[R] x)) :=
  scalarChangeLinearEquiv_numerator G H f ha e he n s x

omit he

private def degreeScalarAwayMap : DegreeW G ha →+* DegreeW' G H f ha := Away.map (changedGradedMap G H f) a

include he

private theorem scalarChangeLinearEquiv_tmul (s : S) (z : DegreeW G ha) :
    scalarChangeLinearEquiv G H f ha e he (s ⊗ₜ[R] z) =
      algebraMap S (DegreeW' G H f ha) s * degreeScalarAwayMap G H f ha z := by
  obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective G ha z
  let x' : G (homogeneousAwayDegree d n) := ⟨x, by simpa using hx⟩
  change scalarChangeLinearEquiv G H f ha e he (s ⊗ₜ[R] homogeneousAwayNumeratorOfDegree G ha n x') = _
  rw [scalarChangeLinearEquiv_numerator]
  let y := componentEquivalence G H e (homogeneousAwayDegree d n) (s ⊗ₜ[R] x')
  have hy : y.val = s • f x := he (homogeneousAwayDegree d n) s x'
  change Away.mk (changedGrading (R := R) H) (degreeChangedDenominator_mem G H f ha) n y.val _ =
    algebraMap S (DegreeW' G H f ha) s * degreeScalarAwayMap G H f ha (Away.mk G ha n x hx)
  have hm : degreeScalarAwayMap G H f ha (Away.mk G ha n x hx) =
      Away.mk (changedGrading (R := R) H) (degreeChangedDenominator_mem G H f ha) n (f x) (f.map_mem hx) :=
    Away.map_mk (changedGradedMap G H f) a ha n x hx
  rw [hm]
  apply HomogeneousLocalization.val_injective
  simp only [Away.val_mk, hy, Algebra.smul_def, HomogeneousLocalization.val_mul,
    RingHom.algebraMap_toAlgebra, RingHom.comp_apply, fromZeroRingHom, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, HomogeneousLocalization.val_mk, Localization.mk_mul]
  congr 1
  change _ = (1 : Submonoid.powers (f a)) * _
  rw [one_mul]

private def scalarChangeAsSLinear : S ⊗[R] DegreeW G ha →ₗ[S] DegreeW' G H f ha where
  toFun := scalarChangeLinearEquiv G H f ha e he
  map_add' := map_add (scalarChangeLinearEquiv G H f ha e he)
  map_smul' s z := by
    induction z using TensorProduct.inductionOn with
    | tmul t x =>
      change scalarChangeLinearEquiv G H f ha e he ((s * t) ⊗ₜ[R] x) =
        s • scalarChangeLinearEquiv G H f ha e he (t ⊗ₜ[R] x)
      rw [scalarChangeLinearEquiv_tmul, scalarChangeLinearEquiv_tmul, Algebra.smul_def, map_mul, mul_assoc]
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

private def scalarChangeAsSLinearEquiv : S ⊗[R] DegreeW G ha ≃ₗ[S] DegreeW' G H f ha :=
  LinearEquiv.ofBijective (scalarChangeAsSLinear G H f ha e he) (scalarChangeLinearEquiv G H f ha e he).bijective

/-- Scalar change of the homogeneous localization as an algebra. -/
def homogeneousAwayScalarChangeOfDegreeAlgEquiv : S ⊗[R] DegreeW G ha ≃ₐ[S] DegreeW' G H f ha :=
  AlgEquiv.ofLinearEquiv (scalarChangeAsSLinearEquiv G H f ha e he)
    (by
      change scalarChangeLinearEquiv G H f ha e he ((1 : S) ⊗ₜ[R] (1 : DegreeW G ha)) = 1
      rw [scalarChangeLinearEquiv_tmul, map_one, one_mul, map_one])
    (by
      apply LinearMap.map_mul_of_map_mul_tmul
      intro s t x y
      change scalarChangeLinearEquiv G H f ha e he ((s * t) ⊗ₜ[R] (x * y)) =
        scalarChangeLinearEquiv G H f ha e he (s ⊗ₜ[R] x) * scalarChangeLinearEquiv G H f ha e he (t ⊗ₜ[R] y)
      rw [scalarChangeLinearEquiv_tmul, scalarChangeLinearEquiv_tmul, scalarChangeLinearEquiv_tmul]
      simp only [map_mul]
      ring)

/-- The affine chart base change sends pure tensors to scalar multiples of the canonical localization map. -/
theorem homogeneousAwayScalarChangeOfDegreeAlgEquiv_tmul (s : S) (z : DegreeW G ha) :
    homogeneousAwayScalarChangeOfDegreeAlgEquiv G H f ha e he (s ⊗ₜ[R] z) =
      algebraMap S (DegreeW' G H f ha) s * degreeScalarAwayMap G H f ha z :=
  scalarChangeLinearEquiv_tmul G H f ha e he s z

omit he

private abbrev fullGradingMap : changedGrading (R := R) H →+*ᵍ H where
  __ := RingHom.id B
  map_mem {_} {_} h := h

private abbrev restrictedGradingMap : H →+*ᵍ changedGrading (R := R) H where
  __ := RingHom.id B
  map_mem {_} {_} h := h

private def fullAwayRingEquiv : DegreeW' G H f ha ≃+* actualChangedAway G H f (a := a) :=
  RingEquiv.ofRingHom (Away.map (fullGradingMap (R := R) H) (f a))
    (Away.map (restrictedGradingMap (R := R) H) (f a))
    ((Away.map_comp (restrictedGradingMap (R := R) H) (fullGradingMap (R := R) H) (f a)).symm.trans
      (Away.map_id H (f a)))
    ((Away.map_comp (fullGradingMap (R := R) H) (restrictedGradingMap (R := R) H) (f a)).symm.trans
      (Away.map_id (changedGrading (R := R) H) (f a)))

private def fullAwayAlgEquiv : DegreeW' G H f ha ≃ₐ[S] actualChangedAway G H f (a := a) where
  __ := fullAwayRingEquiv G H f ha
  commutes' s := by
    let y := algebraMap S (H 0) s
    let y' : changedGrading (R := R) H 0 := ⟨y.val, y.property⟩
    change Away.map (fullGradingMap (R := R) H) (f a)
      (fromZeroRingHom (changedGrading (R := R) H) (Submonoid.powers (f a)) y') =
        fromZeroRingHom H (Submonoid.powers (f a)) y
    have h := congrArg (Away.map (fullGradingMap (R := R) H) (f a))
      (homogeneousAwayNumeratorOfDegree_zero (changedGrading (R := R) H) (degreeChangedDenominator_mem G H f ha) y').symm
    refine h.trans (Eq.trans ?_ (homogeneousAwayNumeratorOfDegree_zero H (f.map_mem ha) y))
    exact Away.map_mk (fullGradingMap (R := R) H) (f a) (degreeChangedDenominator_mem G H f ha) 0 y'.val (by simp [y'])

private theorem fullAwayAlgEquiv_map (z : DegreeW G ha) :
    fullAwayAlgEquiv G H f ha (degreeScalarAwayMap G H f ha z) = Away.map f a z :=
  Away.map_map (changedGradedMap G H f) (fullGradingMap (R := R) H) a z

include he

/-- The homogeneous affine chart after coefficient change, presented in its actual new grading. -/
def homogeneousAwayScalarChangeOfDegree : S ⊗[R] DegreeW G ha ≃ₐ[S] actualChangedAway G H f (a := a) :=
  (homogeneousAwayScalarChangeOfDegreeAlgEquiv G H f ha e he).trans (fullAwayAlgEquiv G H f ha)

/-- The two maps from the tensor factors are the new coefficients and the actual localization map. -/
theorem homogeneousAwayScalarChangeOfDegree_tmul (s : S) (z : DegreeW G ha) :
    homogeneousAwayScalarChangeOfDegree G H f ha e he (s ⊗ₜ[R] z) =
      algebraMap S (actualChangedAway G H f (a := a)) s * Away.map f a z := by
  rw [homogeneousAwayScalarChangeOfDegree, AlgEquiv.trans_apply, homogeneousAwayScalarChangeOfDegreeAlgEquiv_tmul,
    map_mul, AlgEquiv.commutes, fullAwayAlgEquiv_map]

end HomogeneousDegree

section DegreeOne

variable (ha : a ∈ G 1)
variable (e : ∀ n, S ⊗[R] G n ≃ₗ[S] H n)
  (he : ∀ (n : ℕ) (s : S) (x : G n), (e n (s ⊗ₜ[R] x)).val = s • f x.val)

private abbrev changedDenominator_mem : f a ∈ changedGrading (R := R) H 1 := f.map_mem ha
private abbrev W (_ha : a ∈ G 1) := Away G a
private abbrev W' (_ha : a ∈ G 1) := Away (changedGrading (R := R) H) (f a)
private abbrev degreeEquivalence (n : ℕ) : S ⊗[R] G n ≃ₗ[R] changedGrading (R := R) H n :=
  (e n).restrictScalars R

private def scalarAwayMap : W G ha →+* W' G H f ha := Away.map (changedGradedMap G H f) a

include he

/-- The original degree-one module comparison. -/
def homogeneousAwayScalarChangeLinearEquiv : S ⊗[R] W G ha ≃ₗ[R] W' G H f ha :=
  homogeneousAwayScalarChangeOfDegreeLinearEquiv G H f ha e he

/-- The comparison retains the original degree-one homogeneous fractions. -/
theorem homogeneousAwayScalarChangeLinearEquiv_numerator (n : ℕ) (s : S) (x : G n) :
    homogeneousAwayScalarChangeLinearEquiv G H f ha e he (s ⊗ₜ[R] homogeneousAwayNumerator G ha n x) =
      homogeneousAwayNumerator (changedGrading (R := R) H) (changedDenominator_mem G H f ha) n (degreeEquivalence G H e n (s ⊗ₜ[R] x)) :=
  homogeneousAwayScalarChangeOfDegreeLinearEquiv_numerator G H f ha e he n s x

/-- The original degree-one homogeneous localization as an algebra. -/
def homogeneousAwayScalarChangeAlgEquiv : S ⊗[R] W G ha ≃ₐ[S] W' G H f ha :=
  homogeneousAwayScalarChangeOfDegreeAlgEquiv G H f ha e he

/-- The original scalar multiple of the degree-one chart map. -/
theorem homogeneousAwayScalarChangeAlgEquiv_tmul (s : S) (z : W G ha) :
    homogeneousAwayScalarChangeAlgEquiv G H f ha e he (s ⊗ₜ[R] z) =
      algebraMap S (W' G H f ha) s * scalarAwayMap G H f ha z :=
  homogeneousAwayScalarChangeOfDegreeAlgEquiv_tmul G H f ha e he s z

/-- The original degree-one chart in its actual new grading. -/
def homogeneousAwayScalarChange : S ⊗[R] W G ha ≃ₐ[S] actualChangedAway G H f (a := a) :=
  homogeneousAwayScalarChangeOfDegree G H f ha e he

/-- The original maps of the two tensor factors in degree one. -/
theorem homogeneousAwayScalarChange_tmul (s : S) (z : W G ha) :
    homogeneousAwayScalarChange G H f ha e he (s ⊗ₜ[R] z) =
      algebraMap S (actualChangedAway G H f (a := a)) s * Away.map f a z :=
  homogeneousAwayScalarChangeOfDegree_tmul G H f ha e he s z

end DegreeOne

end WP.AlgebraicGeometry
