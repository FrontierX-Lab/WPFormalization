import Papers.WP.Proof.AlgebraicGeometry.ActualLinePowerRationalFrameEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionRingGroundAlgebra

/-! A rational framed evaluation as an algebra homomorphism on the
entire graded ring of the original curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
    (q : X ⟶ pt K) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
    {i : ι} (p : pt K ⟶ X) (hi : ⊤ ≤ p ⁻¹ᵁ ((⊤ : X.Opens) ⊓ O i))

local notation "Grade" => actualZariskiLinePowerSections O u
local notation "A" => actualAffineSectionRing q O u

private abbrev ρ :=
  (p.appLE ((⊤ : X.Opens) ⊓ O i) ⊤ hi ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom

def evalGrade (n : ℕ) : Grade n →+ K where
  toFun := actualLinePowerRationalFrameEvaluation O u p hi
  map_zero' := map_zero (ρ O p hi)
  map_add' a b := map_add (ρ O p hi) (a.val i) (b.val i)

def evalRing : actualZariskiLineSectionRing O u →+* K :=
  DirectSum.toSemiring (evalGrade O u p hi)
    (by
      change ρ O p hi (↑(1 : ℤ) : Γ(X, (⊤ : X.Opens) ⊓ O i)) = 1
      simp)
    (fun a b => map_mul (ρ O p hi) (a.val i) (b.val i))

theorem evalRing_of (d : ℕ) (s : Grade d) :
    evalRing O u p hi (DirectSum.of Grade d s) =
      actualLinePowerRationalFrameEvaluation O u p hi s :=
  DirectSum.toSemiring_of _ _ _ d s

def eval (hp : p ≫ q = 𝟙 _) : A →ₐ[K] K where
  __ := evalRing O u p hi
  commutes' k := by
    let _ : Module K (Grade 0) := Module.compHom _ (constants q).hom
    let H := actualLinePowerRationalFrameEvaluationLinear O u p hi q hp 0
    let t : Grade 0 := 1
    have he : H t = 1 := by
      change ρ O p hi (↑(1 : ℤ) : Γ(X, (⊤ : X.Opens) ⊓ O i)) = 1
      simp
    rw [actualAffineSectionRing_algebraMap]
    change evalRing O u p hi (DirectSum.of Grade 0 _) = k
    rw [evalRing_of]
    have hv := H.map_smul k t
    rw [he, smul_eq_mul, mul_one] at hv
    refine Eq.trans ?_ hv
    apply congrArg (actualLinePowerRationalFrameEvaluation O u p hi)
    apply Subtype.ext
    funext j
    change openCoefficientRestriction (le_top : (⊤ : X.Opens) ⊓ O j ≤ ⊤)
      (affineGroundConstantsTop q k) =
        openCoefficientRestriction le_top (constants q k) * (↑(1 : ℤ) : Γ(X, ⊤ ⊓ O j))
    rw [Int.cast_one, mul_one]
    rfl

theorem eval_of (hp : p ≫ q = 𝟙 _) (d : ℕ) (s : Grade d) :
    eval q O u p hi hp (actualAffineSectionRing_gradeInclusion q O u d s) =
      actualLinePowerRationalFrameEvaluation O u p hi s :=
  evalRing_of O u p hi d s

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
