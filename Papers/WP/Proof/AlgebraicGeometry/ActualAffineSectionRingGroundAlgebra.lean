import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePowerFlatSections
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionRingGrading
import Mathlib.RingTheory.TensorProduct.Maps

/-! The actual ground algebra structure of the section ring and the
canonical ring homomorphism under affine base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}} {ι : Type}

/-- The original section ring as an algebra over the actual affine base. -/
def actualAffineSectionRing (_projection : X ⟶ Spec (CommRingCat.of R))
    (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j)) : Type :=
  actualZariskiLineSectionRing O u

variable (q : X ⟶ Spec (CommRingCat.of R)) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

instance : CommRing (actualAffineSectionRing q O u) :=
  inferInstanceAs (CommRing (actualZariskiLineSectionRing O u))

instance actualAffineSectionRing_groundAlgebra : Algebra R (actualAffineSectionRing q O u) :=
  ((actualZariskiLineSectionRing_structureMap O u).comp (affineGroundConstantsTop q).hom).toAlgebra

/-- The structural scalars in the actual homogeneous section ring are
the pullbacks along the original scheme projection. -/
theorem actualAffineSectionRing_algebraMap (r : R) :
    algebraMap R (actualAffineSectionRing q O u) r =
      actualZariskiLineSectionRing_structureMap O u (affineGroundConstantsTop q r) := rfl

/-- The original ground-linear sections in each literal power of the line. -/
abbrev actualAffinePowerSections (d : ℕ) : ModuleCat R :=
  ((affineGroundModuleSheafFunctor q).obj
    (actualZariskiGluedLine O (fun i j => u i j ^ d))).obj.obj (op ⊤)

local notation "Grade" => actualZariskiLinePowerSections O u
local notation "GroundGrade" => (fun d : ℕ => (actualAffinePowerSections q O u d : Type))
local notation "A" => actualAffineSectionRing q O u

/-- The injection of the actual homogeneous section is linear over the
same original affine ground, using the actual structure morphism. -/
def actualAffineSectionRing_gradeInclusion (d : ℕ) : GroundGrade d →ₗ[R] A where
  __ := DirectSum.of GroundGrade d
  map_smul' r a := by
    let M := actualZariskiGluedLine O (fun i j => u i j ^ d)
    have htop : affineGroundConstants q ⊤ = affineGroundConstantsTop q :=
      congrArg ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ ·) q.appLE_eq_app
    have h : (r • a : GroundGrade d) = (affineGroundConstantsTop q r) • (show Grade d from a) := by
      rw [← htop]
      exact affineGroundModuleSheafFunctor_smul q M ⊤ r a
    change (DirectSum.of Grade d (r • a) : A) =
      @Mul.mul A _ (actualZariskiLineSectionRing_structureMap O u
        (affineGroundConstantsTop q r)) (DirectSum.of Grade d a)
    rw [h]
    exact (actualZariskiLineSectionRing_structureMap_mul_of O u
      (affineGroundConstantsTop q r) d a).symm

/-- The original direct sum of ground-linear power sections is the
underlying ground module of the actual section ring. -/
def actualAffineSectionRing_directSumEquiv : (⨁ d : ℕ, GroundGrade d) ≃ₗ[R] A := by
  let f : (⨁ d : ℕ, GroundGrade d) →ₗ[R] A :=
    DirectSum.toModule R ℕ A (actualAffineSectionRing_gradeInclusion q O u)
  let g : (⨁ d : ℕ, GroundGrade d) →+ (⨁ d : ℕ, GroundGrade d) := f.toAddMonoidHom
  have h : g = AddMonoidHom.id _ := by
    apply DirectSum.addHom_ext (β := GroundGrade)
    intro i a
    change f (DirectSum.of GroundGrade i a) = DirectSum.of GroundGrade i a
    change f (DirectSum.lof R ℕ GroundGrade i a) =
      (actualAffineSectionRing_gradeInclusion q O u i) a
    exact DirectSum.toModule_lof R (φ := actualAffineSectionRing_gradeInclusion q O u) i a
  exact LinearEquiv.ofBijective f <| by
    change Function.Bijective g
    rw [h]
    exact Function.bijective_id

/-- In the ground-linear direct sum, each original power injects into
the section ring as the same homogeneous element. -/
theorem actualAffineSectionRing_directSumEquiv_of (d : ℕ) (a : GroundGrade d) :
    actualAffineSectionRing_directSumEquiv q O u (DirectSum.lof R ℕ GroundGrade d a) =
      (DirectSum.of Grade d a : A) :=
  DirectSum.toModule_lof R (φ := actualAffineSectionRing_gradeInclusion q O u) d a

section GroundGrading

private abbrev functions (X : Scheme.{0}) : CommRingCat := Γ(X, ⊤)

private abbrev functionGroundAlgebra : Algebra R (functions X) :=
  (affineGroundConstantsTop q).hom.toAlgebra

local instance : Algebra (functions X) A :=
  inferInstanceAs (Algebra (functions X) (actualZariskiLineSectionRing O u))

private abbrev functionGrade (d : ℕ) : Submodule (functions X) A :=
  actualZariskiLineSectionRing_grade O u d

local instance : GradedAlgebra (functionGrade q O u) :=
  inferInstanceAs (GradedAlgebra (actualZariskiLineSectionRing_grade O u))

/-- The same actual grading over the original affine base, with exactly
the original homogeneous section inclusions. -/
def actualAffineSectionRing_grade (d : ℕ) : Submodule R A := by
  letI := functionGroundAlgebra q
  letI : IsScalarTower R (functions X) A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (functionGrade q O u d).restrictScalars R

/-- The original internal power grading over the actual affine ground. -/
instance actualAffineSectionRing_gradedAlgebra :
    GradedAlgebra (actualAffineSectionRing_grade q O u) := by
  letI := functionGroundAlgebra q
  letI : IsScalarTower R (functions X) A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact inferInstanceAs (GradedAlgebra (fun d => (functionGrade q O u d).restrictScalars R))

/-- An element has the specified actual degree precisely when it is
the image of an original homogeneous section of that power. -/
theorem actualAffineSectionRing_grade_eq_range (d : ℕ) :
    actualAffineSectionRing_grade q O u d =
      LinearMap.range (actualAffineSectionRing_gradeInclusion q O u d) :=
  SetLike.ext' rfl

end GroundGrading

section Pullback

variable {K : Type} [CommRing K] [Algebra R K] {Y : Scheme.{0}}
  (p : Y ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X)
  (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))

private abbrev O' (i : ι) := g ⁻¹ᵁ O i
private abbrev u' (i j : ι) : Γ(Y, O' O g i ⊓ O' O g j) :=
  actualZariskiGluedLine_restrictTransition O u g i j

include H in
/-- The original maps on constants follow the original Cartesian square. -/
theorem actualAffineSectionRing_groundMap_comp :
    affineGroundConstantsTop q ≫ g.appTop =
      CommRingCat.ofHom (algebraMap R K) ≫ affineGroundConstantsTop p := by
  have h := affineGroundConstants_app q p g H.w (⊤ : X.Opens)
  rw [show affineGroundConstants q ⊤ = affineGroundConstantsTop q by
    unfold affineGroundConstants affineGroundConstantsTop
    exact congrArg ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ ·) q.appLE_eq_app,
    show affineGroundConstants p (g ⁻¹ᵁ (⊤ : X.Opens)) = affineGroundConstantsTop p by
      unfold affineGroundConstants affineGroundConstantsTop
      exact congrArg ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ ·) p.appLE_eq_app] at h
  exact h

private abbrev source := actualAffineSectionRing q O u
private abbrev target := actualAffineSectionRing p (O' O g) (u' O u g)

local instance : Algebra R (target O u p g) :=
  ((algebraMap K (target O u p g)).comp (algebraMap R K)).toAlgebra

/-- Actual base change of the section ring is a homomorphism of
algebras over the original affine ground. -/
def actualAffineSectionRing_pullback :
    source q O u →ₐ[R] target O u p g where
  __ := actualZariskiLineSectionRing_pullback O u g
  commutes' r := by
    change actualZariskiLineSectionRing_pullback O u g
        (actualZariskiLineSectionRing_structureMap O u (affineGroundConstantsTop q r)) =
      actualZariskiLineSectionRing_structureMap (O' O g) (u' O u g)
        (affineGroundConstantsTop p (algebraMap R K r))
    have image := RingHom.congr_fun (actualZariskiLineSectionRing_pullback_structureMap O u g)
      (affineGroundConstantsTop q r)
    have scalar := ConcreteCategory.congr_hom (actualAffineSectionRing_groundMap_comp q p g H) r
    exact image.trans
      (congrArg (actualZariskiLineSectionRing_structureMap (O' O g) (u' O u g)) scalar)

local instance : IsScalarTower R K (target O u p g) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The actual section-ring comparison from the scalar extension uses
the literal pullback of every original section. -/
def actualAffineSectionRing_tensorMap :
    K ⊗[R] source q O u →ₐ[K] target O u p g :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) (actualAffineSectionRing_pullback q O u p g H)
    (fun _ _ => Commute.all _ _)

/-- On pure tensors the actual ring comparison multiplies the exact
coefficientwise pullback by the new ground scalar. -/
theorem actualAffineSectionRing_tensorMap_tmul (b : K) (a : source q O u) :
    actualAffineSectionRing_tensorMap q O u p g H (b ⊗ₜ[R] a) =
      b • (actualAffineSectionRing_pullback q O u p g H a) := by
  unfold actualAffineSectionRing_tensorMap
  rw [Algebra.TensorProduct.lift_tmul, Algebra.smul_def]
  rfl

end Pullback

end WP.AlgebraicGeometry.MarkedCurves
