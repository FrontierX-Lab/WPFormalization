import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedProjectiveScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualConstantSchemeAutomorphismBaseChange

/-! Compatibility of the original Cartesian weighted projective schemes in scalar towers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousIdeal MvPolynomial
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S T ι : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (w : ι → ℕ)

private abbrev G (K : Type) [CommRing K] := weightedHomogeneousSubmodule K w
local instance weightedProjectiveScalarTowerGrading (K : Type) [CommRing K] :
    GradedAlgebra (G w K) :=
  weightedGradedAlgebra _ _
local notation "P[" K "]" => Proj (G w K)
local notation "π[" K "]" => gradedProjToCoefficients (G w K)

omit [Algebra R T] in
private theorem proj_map_congr {f g : G w R →+*ᵍ G w T}
    (hf : irrelevant (G w T) ≤ (irrelevant (G w R)).map f)
    (hg : irrelevant (G w T) ≤ (irrelevant (G w R)).map g) (h : f = g) :
    Proj.map f hf = Proj.map g hg := by
  subst g
  rfl

/-- Scalar extension by the identity does not move the original projective scheme. -/
theorem actualWeightedProjectiveScalarMap_id :
    actualWeightedProjectiveScalarMap R R w = 𝟙 (P[R]) := by
  let f := actualWeightedProjectiveGradedCoefficients R R w
  obtain ⟨hf, h⟩ := actualWeightedProjectiveScalarMap_eq_ProjMap R R w
  have he : f = .id (G w R) := by
    apply GradedRingHom.ext
    intro z
    exact MvPolynomial.map_id z
  rw [h]
  exact (proj_map_congr w hf (by simp) he).trans Proj.map_id

/-- The original polynomial coefficient maps compose on the actual projective schemes. -/
theorem actualWeightedProjectiveScalarMap_comp [Algebra S T] [IsScalarTower R S T] :
    actualWeightedProjectiveScalarMap S T w ≫ actualWeightedProjectiveScalarMap R S w =
      actualWeightedProjectiveScalarMap R T w := by
  let f := actualWeightedProjectiveGradedCoefficients R S w
  let g := actualWeightedProjectiveGradedCoefficients S T w
  let h := actualWeightedProjectiveGradedCoefficients R T w
  obtain ⟨hf, h₁⟩ := actualWeightedProjectiveScalarMap_eq_ProjMap R S w
  obtain ⟨hg, h₂⟩ := actualWeightedProjectiveScalarMap_eq_ProjMap S T w
  obtain ⟨hh, h₃⟩ := actualWeightedProjectiveScalarMap_eq_ProjMap R T w
  have hEq : g.comp f = h := by
    apply GradedRingHom.ext
    intro z
    change MvPolynomial.map (algebraMap S T) (MvPolynomial.map (algebraMap R S) z) =
      MvPolynomial.map (algebraMap R T) z
    rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq R S T]
  rw [h₂, h₁, h₃, ← Proj.map_comp f g hf hg]
  exact proj_map_congr w (irrelevant_le_map_comp hf hg) hh hEq

/-- The same original weighted Proj as the literal Cartesian scheme. -/
def actualWeightedProjectiveCartesianModel :
    P[S] ≅ pullback (Spec.algebraMap R S) (π[R]) :=
  (actualWeightedProjectiveScalarMap_isPullback R S w).flip.isoPullback

@[reassoc (attr := simp)]
theorem actualWeightedProjectiveCartesianModel_hom_fst :
    (actualWeightedProjectiveCartesianModel (R := R) (S := S) w).hom ≫
      pullback.fst (Spec.algebraMap R S) (π[R]) = π[S] :=
  (actualWeightedProjectiveScalarMap_isPullback R S w).flip.isoPullback_hom_fst

@[reassoc (attr := simp)]
theorem actualWeightedProjectiveCartesianModel_hom_snd :
    (actualWeightedProjectiveCartesianModel (R := R) (S := S) w).hom ≫
      pullback.snd (Spec.algebraMap R S) (π[R]) = actualWeightedProjectiveScalarMap R S w :=
  (actualWeightedProjectiveScalarMap_isPullback R S w).flip.isoPullback_hom_snd

/-- The affine scalar test on the literal Cartesian scheme is the coefficient map of Proj. -/
theorem actualWeightedProjectiveCartesianModel_natural (x : S →ₐ[R] T) :
    let : Algebra S T := x.toRingHom.toAlgebra
    (actualWeightedProjectiveCartesianModel (R := R) (S := T) w).hom ≫
        actualConstantSchemeTestMorphism (π[R]) x =
      actualWeightedProjectiveScalarMap S T w ≫
        (actualWeightedProjectiveCartesianModel (R := R) (S := S) w).hom := by
  let : Algebra S T := x.toRingHom.toAlgebra
  let : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun t => (x.commutes t).symm
  let eS := actualWeightedProjectiveCartesianModel (R := R) (S := S) w
  let eT := actualWeightedProjectiveCartesianModel (R := R) (S := T) w
  let aS := Spec.algebraMap R S
  let aT := Spec.algebraMap R T
  let f := actualWeightedProjectiveScalarMap S T w
  let g := actualConstantSchemeTestMorphism (π[R]) x
  have hSF : eS.hom ≫ pullback.fst aS (π[R]) = π[S] :=
    actualWeightedProjectiveCartesianModel_hom_fst w
  have hTF : eT.hom ≫ pullback.fst aT (π[R]) = π[T] :=
    actualWeightedProjectiveCartesianModel_hom_fst w
  have hSS : eS.hom ≫ pullback.snd aS (π[R]) = actualWeightedProjectiveScalarMap R S w :=
    actualWeightedProjectiveCartesianModel_hom_snd w
  have hTS : eT.hom ≫ pullback.snd aT (π[R]) = actualWeightedProjectiveScalarMap R T w :=
    actualWeightedProjectiveCartesianModel_hom_snd w
  apply pullback.hom_ext
  · change (eT.hom ≫ g) ≫ pullback.fst aS (π[R]) = (f ≫ eS.hom) ≫ pullback.fst aS (π[R])
    rw [Category.assoc, actualConstantSchemeTestMorphism_fst, ← Category.assoc, hTF,
      Category.assoc, hSF]
    exact (actualWeightedProjectiveScalarMap_isPullback S T w).w.symm
  · change (eT.hom ≫ g) ≫ pullback.snd aS (π[R]) = (f ≫ eS.hom) ≫ pullback.snd aS (π[R])
    rw [Category.assoc, actualConstantSchemeTestMorphism_snd, hTS, Category.assoc, hSS]
    exact (actualWeightedProjectiveScalarMap_comp (R := R) (S := S) (T := T) w).symm

end WP.AlgebraicGeometry.MarkedCurves
