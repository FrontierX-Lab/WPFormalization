import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveGaugeParameterAction
import Papers.WP.Proof.AlgebraicGeometry.ActualConstantMarkedAutomorphismFieldTests

/-! The actual affine matrix parameters act on the original marked closed curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {n : ℕ} (d : ℕ)

private abbrev G := weightedHomogeneousSubmodule K (fun _ : Fin n => d)
local notation "W" => G (K := K) (n := n) d
local instance projectiveGaugeCurveAutomorphismGrading :
    GradedAlgebra W :=
  weightedGradedAlgebra _ _

private abbrev ground := gradedProjToCoefficients W
private abbrev fieldAction (m : ActualInverseMatrixCoordinates K n) :=
  actualWeightedProjectiveMatrixIso d m.val.1 m.val.2 m.property.1 m.property.2

variable {Ω : Type} (M : Ω → ActualInverseMatrixCoordinates K n)

private abbrev D := actualProjectiveGaugeParameterClosure M
private abbrev aD := Spec.algebraMap K (D M)
private abbrev U := actualProjectiveGaugeParameterMatrix M (AlgHom.id K (D M))

set_option maxHeartbeats 1500000 in
-- Test the original marked sections of the closed curve over the same matrix parameter closure.
/-- The actual universal projective action restricts to the original
marked closed curve, preserving its original projection and marked sections. -/
theorem exists_actualProjectiveGaugeCurveAutomorphism {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) [IsSeparated q]
    (i : X ⟶ Proj W) [IsClosedImmersion i] (hi : i ≫ ground d = q)
    (C : X.OpenCover) (A : C.I₀ → Type)
    [∀ j, CommRing (A j)] [∀ j, IsDomain (A j)] [∀ j, Algebra K (A j)]
    (e : ∀ j, C.X j ≅ Spec (CommRingCat.of (A j)))
    (he : ∀ j, C.f j ≫ q = (e j).hom ≫ Spec.algebraMap K (A j))
    {κ : Type} (s : κ → (Spec (CommRingCat.of K) ⟶ X)) (hs : ∀ k, s k ≫ q = 𝟙 _)
    (b : Ω → (X ≅ X)) (hb : ∀ j k, s k ≫ (b j).hom = s k)
    (hActs : ∀ j, (b j).hom ≫ i = i ≫ (fieldAction d (M j)).hom) :
    ∃ v : pullback (aD M) q ≅ pullback (aD M) q,
      v.hom ≫ pullback.fst (aD M) q = pullback.fst (aD M) q ∧
      v.hom ≫ actualConstantSchemeMorphism (D := D M) i hi =
        actualConstantSchemeMorphism (D := D M) i hi ≫
          (actualProjectiveGaugeUniversalAction d M).hom ∧
      ∀ k, actualConstantSchemeSection (D := D M) (s k) (hs k) ≫ v.hom =
        actualConstantSchemeSection (D := D M) (s k) (hs k) := by
  let a := actualProjectiveGaugeUniversalAction d M
  let t := actualProjectiveGaugeParameterClosureTest M
  have h₀ : ∀ z, (∀ j, t j z = 0) → z = 0 :=
    actualRationalParameterClosurePoint_zero (actualProjectiveGaugeParameterTest M)
  have ha := actualConstantWeightedProjectiveMatrixIso_over (K := K) d
    (U M).val.1 (U M).val.2 (U M).property.1 (U M).property.2
  refine exists_actualConstantMarkedAutomorphismOfFieldTests q (ground d) i hi
    C A e he t h₀ s hs a ha b hb fun j => ?_
  rw [← Category.assoc, hActs, Category.assoc, actualProjectiveGaugeUniversalAction_fieldTest]

end WP.AlgebraicGeometry.MarkedCurves
