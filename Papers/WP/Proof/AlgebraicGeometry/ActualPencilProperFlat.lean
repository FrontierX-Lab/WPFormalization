import Papers.WP.Proof.AlgebraicGeometry.ActualPencilParameterProj
import Papers.WP.Proof.AlgebraicGeometry.ActualGradedProjEventuallyFlat
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! Flatness and properness of the parameter Proj over its coefficient base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open Table MvPolynomial

variable {m r : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (p : Coord (weight m r) none →ₐ[ℂ] R)

attribute [local instance] standardGrading

theorem fibre_finiteType : Algebra.FiniteType R (Fibre p) := by
  let _ : IsScalarTower R (MvPolynomial Bool R) (Fibre p) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType R (MvPolynomial Bool R))
    inferInstance

theorem ground_flat : Flat (ground p) := by
  apply gradedProjToCoefficients_flat_of_eventuallyFlat (grade p) 0
  intro n _
  let _ := Module.Free.of_basis (pieceBasis p n)
  infer_instance

theorem ground_proper : IsProper (ground p) := by
  let _ := fibre_finiteType p
  let _ : IsScalarTower R (grade p 0) (Fibre p) := ⟨fun r a b => by
    change (r • (a : Fibre p)) * b = r • ((a : Fibre p) * b)
    exact smul_mul_assoc r (a : Fibre p) b⟩
  let _ : Algebra.FiniteType (grade p 0) (Fibre p) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R (grade p 0) (Fibre p)
  let _ : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R (grade p 0)))) :=
    (IsFinite.SpecMap_iff _).mpr
      (RingHom.finite_algebraMap.mpr (Module.Finite.of_basis (pieceBasis p 0)))
  change IsProper (Proj.toSpecZero (grade p) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (grade p 0))))
  infer_instance


end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
