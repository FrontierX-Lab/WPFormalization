import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicCechTripleComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechTripleNormalization

/-! The original stable logarithmic triple comparison in the actual
normalized tensor coordinates of each marked family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem conjugateRingHom_comp {X Y Z B : Type}
    [CommRing X] [CommRing Y] [CommRing Z] [CommRing B]
    (x : X ≃+* B) (y : Y ≃+* B) (z : Z ≃+* B)
    (a : Y →+* X) (b : Z →+* Y) (c : Z →+* X) (h : a.comp b = c) :
    (x.toRingHom.comp (a.comp y.symm.toRingHom)).comp
        (y.toRingHom.comp (b.comp z.symm.toRingHom)) =
      x.toRingHom.comp (c.comp z.symm.toRingHom) := by
  apply RingHom.ext
  intro t
  change x (a (y.symm (y (b (z.symm t))))) = x (c (z.symm t))
  rw [RingEquiv.symm_apply_apply]
  exact congrArg x (DFunLike.congr_fun h (z.symm t))

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
  [IsLocallyNoetherian (Spec (CommRingCat.of S))]
  [IsLocallyNoetherian (Spec (CommRingCat.of (S ⊗[R] (S ⊗[R] S))))]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)

local notation "B" => actualStableLogarithmicFiniteFrameSectionAlgebra F

local instance : Algebra R B := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
local instance : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun _ => rfl

private abbrev cover := Spec.map (CommRingCat.ofHom (algebraMap R S))
private abbrev left := pullback.fst (cover (R := R) (S := S)) (cover (R := R) (S := S))
private abbrev right := pullback.snd (cover (R := R) (S := S)) (cover (R := R) (S := S))

variable (a : cartesianStableFamily F (left (R := R) (S := S)) ≅
    cartesianStableFamily F (right (R := R) (S := S)))

private abbrev e₁ := (normalizeTripleFirst (R := R) (S := S) (A := B)).toRingEquiv
private abbrev e₂ := (normalizeTripleMiddle (R := R) (S := S) (A := B)).toRingEquiv
private abbrev e₃ := (normalizeTripleLast (R := R) (S := S) (A := B)).toRingEquiv

/-- The actual first-pair logarithmic comparison in normalized triple coordinates. -/
def actualStableLogarithmicNormalizedTripleComparison₁₂ :
    (S ⊗[R] (S ⊗[R] B)) →+* (S ⊗[R] (S ⊗[R] B)) :=
  (e₂ (R := R) F).toRingHom.comp ((actualStableLogarithmicTripleForwardComparison₁₂ F a).comp
    (e₁ (R := R) F).symm.toRingHom)

/-- The actual last-pair logarithmic comparison in normalized triple coordinates. -/
def actualStableLogarithmicNormalizedTripleComparison₂₃ :
    (S ⊗[R] (S ⊗[R] B)) →+* (S ⊗[R] (S ⊗[R] B)) :=
  (e₃ (R := R) F).toRingHom.comp ((actualStableLogarithmicTripleForwardComparison₂₃ F a).comp
    (e₂ (R := R) F).symm.toRingHom)

/-- The actual outer-pair logarithmic comparison in normalized triple coordinates. -/
def actualStableLogarithmicNormalizedTripleComparison₁₃ :
    (S ⊗[R] (S ⊗[R] B)) →+* (S ⊗[R] (S ⊗[R] B)) :=
  (e₃ (R := R) F).toRingHom.comp ((actualStableLogarithmicTripleForwardComparison₁₃ F a).comp
    (e₁ (R := R) F).symm.toRingHom)

/-- All three actual comparisons satisfy the original cocycle in the
normalized triple affine tensor coordinates. -/
theorem actualStableLogarithmicNormalizedTripleComparison_comp
    (h : StableMarkedCechCocycle (cover (R := R) (S := S)) F a) :
    (actualStableLogarithmicNormalizedTripleComparison₂₃ F a).comp
      (actualStableLogarithmicNormalizedTripleComparison₁₂ F a) =
      actualStableLogarithmicNormalizedTripleComparison₁₃ F a :=
  conjugateRingHom_comp (e₃ (R := R) F) (e₂ (R := R) F) (e₁ (R := R) F)
    (actualStableLogarithmicTripleForwardComparison₂₃ F a)
    (actualStableLogarithmicTripleForwardComparison₁₂ F a)
    (actualStableLogarithmicTripleForwardComparison₁₃ F a)
    (actualStableLogarithmicTripleForwardComparison_comp F a h)

end WP.AlgebraicGeometry.MarkedCurves
