import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphAdjunction

/-! The differential of a graph equation ignores its varying constant term. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Graph

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "P" => Scheme.Modules.pullback
local notation "δ" => actualValuationAtlasDerivative
open Adjunction Sections WP.Geometry.SectionConormal.Comparison
open Opposite KaehlerDifferential

variable {R : Type} [CommRing R] {X Y : Scheme.{0}}

private theorem unramified {A B : Type} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Algebra.Etale R A]
    (x : A) : D R B (algebraMap A B x) = 0 := by
  rw [← KaehlerDifferential.map_D R R A B, Subsingleton.elim (D R A x) 0, map_zero]

variable {p : Y ⟶ pt R} {T : (pt R).Opens} {W : Y.Opens}

private theorem tower (hW : IsAffineOpen W) (hT : IsAffineOpen T) (l : W ≤ p ⁻¹ᵁ T) :
    letI := actualAffineMapAlgebra hT.fromSpec
    letI := actualAffineMapAlgebra (hW.fromSpec ≫ p)
    letI := (p.appLE T W l).hom.toAlgebra
    IsScalarTower R Γ(pt R,T) Γ(Y,W) := by
  let _ := actualAffineMapAlgebra hT.fromSpec
  let _ := actualAffineMapAlgebra (hW.fromSpec ≫ p)
  let _ := (p.appLE T W l).hom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  have h := Spec.preimage_comp (Spec.map (p.appLE T W l)) hT.fromSpec
  rw [hT.SpecMap_appLE_fromSpec p hW l, Spec.preimage_map] at h
  exact congrArg CommRingCat.Hom.hom h

theorem remove_constant [Y.IsSeparated]
    (F : ∀ y : Y, ActualRelativeCanonicalModuleFrame p y)
    {y : Y} (hW : IsAffineOpen W) (j : W ≤ (F y).originalOpen)
    (hT : IsAffineOpen T) (l : W ≤ p ⁻¹ᵁ T)
    (a : Γ(Y,W)) (z : Γ(pt R,T)) : δ F hW j (a - p.appLE T W l z) = δ F hW j a := by
  let _ := actualAffineMapAlgebra hT.fromSpec
  let _ := actualAffineMapAlgebra (hW.fromSpec ≫ p)
  let _ := (p.appLE T W l).hom.toAlgebra
  let _ := tower hW hT l
  let _ : Algebra.Etale R Γ(pt R,T) := actualAffineMapAlgebra_etale hT.fromSpec
  have h : D R Γ(Y,W) (p.appLE T W l z) = 0 :=
    unramified (R := R) (B := Γ(Y,W)) z
  change derivative F hW j (D R Γ(Y,W) (a - p.appLE T W l z)) =
    derivative F hW j (D R Γ(Y,W) a)
  rw [map_sub,h,sub_zero]

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Graph
