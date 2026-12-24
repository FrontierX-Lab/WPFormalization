import Papers.WP.Proof.AlgebraicGeometry.ActualSymmetricProjRatioGenerators
import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualPolePresentation

/-! Evaluate a literal projective chart in a normalized line quotient.
For the actual dual of the retained ideal there are only two generators. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace WP.AlgebraicGeometry.ActualProjRatio

variable {A M : Type} [CommRing A] [AddCommMonoid M] [Module A M] (m : M)

private abbrev G := symmetricPresentationGrading
private abbrev g := symmetricPresentationGenerator
local instance ratioEvaluationGrading (R L : Type) [CommRing R] [AddCommMonoid L] [Module R L] :
    GradedAlgebra (G R L) := symmetricPresentation_gradedAlgebra R L

/-- The natural open immersion for the denominator chart. -/
abbrev ι : Spec (CommRingCat.of (Chart (A := A) m)) ⟶ intrinsicSymmetricProj A M :=
  Proj.awayι (G A M) (g A M m) (degree m) Nat.zero_lt_one

theorem chart_range : (ι (A := A) m).opensRange = actualEvaluationOpen (A := A) m :=
  Proj.opensRange_awayι _ _ _ _

variable {B : Type} [CommRing B] (f : A →+* B) (l : M →ₛₗ[f] B)
    (hl : Submodule.span B (Set.range l) = ⊤) (hm : l m = 1)

include hm in
/-- A normalized linear quotient evaluates every actual degree-one ratio
as its numerator. The factorization is an equality of scheme morphisms. -/
theorem evaluation :
    ∃ q : Chart (A := A) m →+* B, (∀ x, q (ratio m x) = l x) ∧
      (∀ a, q (coeff m a) = f a) ∧
      actualSymmetricProjEvaluation f l hl (LinearEquiv.refl B B) =
        Spec.map (CommRingCat.ofHom q) ≫ ι m := by
  let e := LinearEquiv.refl B B
  let k := symmetricProjGradedRestriction f l
  have h (x : M) : intrinsicMarkLineEvaluation e (k (g A M x)) = l x := by
    rw [show k (g A M x) = g B B (l x) from symmetricPresentationSemilinear_generator f l x,
      intrinsicMarkLineEvaluation_generator]
    rfl
  let q := actualRankOneProjChartEvaluation e k (g A M m) ((h m).trans hm)
  have hq (x : M) : q (ratio m x) = l x :=
    (actualRankOneProjChartEvaluation_mk e k _ _ (degree m) 1 _ _).trans (h x)
  refine ⟨q,hq,?_,actualRankOneProjSection_chart e k _ (symmetricProjGradedRestriction_irrelevant
    f l hl) (degree m) _⟩
  intro a
  have ht := hq (a • m)
  rw [ratio_smul,ratio_self,mul_one,map_smulₛₗ,smul_eq_mul,hm,mul_one] at ht
  exact ht

open MarkedCurves

section Ideal

variable (I : Ideal A) (τ : Module.Dual A I)
    (e : IdealDualCoefficientCokernel I ≃ₗ[A ⧸ I] A ⧸ I)
    (hu : IsUnit (e (idealDualCanonicalQuotient I τ)))

private abbrev α := idealDualCoefficientInclusion I 1

include hu in
theorem generated_dual (m : Module.Dual A I)
    (R : Subring (Chart (A := A) m)) (h : ∀ a, coeff m a ∈ R)
    (hα : ratio (A := A) m (α I) ∈ R) (hτ : ratio (A := A) m τ ∈ R) : R = ⊤ := by
  apply generated m R h
  intro x
  obtain ⟨a,b,hx⟩ := actualIdealDual_generated_by_pole I τ e hu x
  have he : idealDualCoefficientInclusion I a = a • α I := by
    rw [α, ← map_smul, smul_eq_mul, mul_one]
  rw [hx,he,ratio_add,ratio_smul,ratio_smul]
  exact R.add_mem (R.mul_mem (h a) hα) (R.mul_mem (h b) hτ)

theorem dual_relation (m : Module.Dual A I) (x : I) :
    coeff m x.val * ratio (A := A) m τ = coeff m (τ x) * ratio (A := A) m (α I) := by
  rw [← ratio_smul, ← ratio_smul, ← actualIdealDualPole_relation, α, ← map_smul,
    smul_eq_mul, mul_one]

end Ideal

end WP.AlgebraicGeometry.ActualProjRatio
