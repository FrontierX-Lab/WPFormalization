import Papers.WP.Proof.AlgebraicGeometry.ActualSignedDegreeCanonical
import Papers.WP.Proof.AlgebraicGeometry.ActualSignedDegreeOrder

/-! Readout of a canonical frame as a regular unit in any other frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.SignedDegree

open Module LinearMap

open WP.AlgebraicGeometry.AffineH1 Opposite

variable {K : Type} [Field K] {X : Scheme.{0}} {m : ℕ}
    {F G : TopCat.Sheaf (ModuleCat.{0} K) X} {V : X.Opens} {U : Fin m → X.Opens}

open WP.Geometry WP.Geometry.ModuleHomSheaf WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1

variable [X.IsSeparated] {g : ℕ} {q : X ⟶ Spec (CommRingCat.of K)}
    (A : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)

variable {W T : X.Opens} {i j : X}

private abbrev E (h : W ≤ (A i).originalOpen) :=
  actualCanonicalModuleAtlasLine_sectionFrame A h

/-- The `j`-frame generator in the `i`-frame, as a literal regular function. -/
def coefficient (h : W ≤ (A i).originalOpen) (l : W ≤ (A j).originalOpen) : Γ(X, W) :=
  E A h ((E A l).symm 1)

theorem coefficient_mul (h : W ≤ (A i).originalOpen) (l : W ≤ (A j).originalOpen)
    (x : Γ(X, W)) :
    coefficient A h l * x = (frame A i).equiv h ((frame A j).symm.equiv l x) := by
  change coefficient A h l * x = E A h ((E A l).symm x)
  calc
    _ = x • E A h ((E A l).symm 1) := mul_comm _ _
    _ = E A h ((E A l).symm x) := by rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]

theorem coefficient_unit (h : W ≤ (A i).originalOpen) (l : W ≤ (A j).originalOpen) :
    IsUnit (coefficient A h l) := by
  rw [IsUnit.isUnit_iff_mulLeft_bijective]
  have he : (fun x => coefficient A h l * x) =
      ⇑((E A l).symm.trans (E A h)) := funext (coefficient_mul A h l)
  rw [he]
  exact LinearEquiv.bijective _

theorem coefficient_restrict (h : W ≤ (A i).originalOpen) (l : W ≤ (A j).originalOpen)
    (k : T ≤ W) :
    restrict k (coefficient A h l) = coefficient A (k.trans h) (k.trans l) := by
  change cut (Functions q) k ((frame A i).equiv h ((frame A j).symm.equiv l
    (show Γ(X, W) from 1))) = _
  rw [(frame A i).restrict, (frame A j).symm.restrict]
  have ho : cut (Functions q) k (show Γ(X, W) from 1) = (show Γ(X, T) from 1) :=
    map_one (restrict k).hom
  rw [ho]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.SignedDegree
