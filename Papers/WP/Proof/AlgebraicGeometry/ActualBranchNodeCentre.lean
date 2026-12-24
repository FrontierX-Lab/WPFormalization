import Papers.WP.Proof.AlgebraicGeometry.ActualBranchLineCentre

/-! Both branches above the contracted origin of the quadratic projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open IsLocalRing


open WP.AlgebraicGeometry.UniversalSmoothing
  WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
open TopologicalSpace
local notation:max "pt " R:max => Spec (CommRingCat.of R)

open BranchTrace NodeLaurent Polynomial WP.Geometry.NodeAlgebra
variable {V : Type} [CommRing V] [IsLocalRing V]
local notation "k" => ResidueField V
local notation "ι" => Spec.map (CommRingCat.ofHom (residue V))
variable {n : ℕ} {N : Scheme.{0}} (T : PointedPrestableFamily (pt V) 0 n)
  (j : N ⟶ T.curve)
local notation "q" => j ≫ T.projection
local notation "Y" => pullback (q) ι
local notation "r" => pullback.snd (q) ι
local notation "c" y:max => pullback.fst T.projection ι (induced j T.projection ι y)

open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {B A U : Type} [CommRing B] [CommRing A] [CommRing U]
    [Algebra V B] [Algebra V[X] A] [Algebra A B]
    [Algebra A U] [Algebra (ResidueField V) U] [Algebra (Polynomial (ResidueField V)) U]
local notation "L" => U ⊗[A] B
local notation "x₀" => algebraMap (Polynomial (k)) U X
local notation "x₁" => algebraMap U (L) (x₀)


variable [IsAlgClosed (ResidueField V)]

theorem node_centre [LocallyOfFiniteType (q)] [GeometricallyReduced (q)]
    (y : ↥(Y)) (hy : IsClosed ({y} : Set ↥(Y))) (hj : GeneralizingMap j)
    {d : V} (hd : d ∈ maximalIdeal V)
    (D : Disc T.projection (c y) (quadraticCoordinate d))
    [Algebra (Localization.Away (quadraticCoordinate d D.s)) B]
    [Algebra (NodeRing V d) B] [Algebra V[X] B]
    [IsScalarTower (NodeRing V d) (Localization.Away (quadraticCoordinate d D.s)) B]
    [IsScalarTower V[X] A B]
    (hx : algebraMap (NodeRing V d) B (nodeX d + nodeY d) = algebraMap V[X] B X)
    (w : pt B ⟶ N) [IsOpenImmersion w]
    (hw : IsPullback w (Spec.algebraMap (Localization.Away (quadraticCoordinate d D.s)) B) j D.inc)
    (hb : w ≫ j ≫ T.projection = Spec.algebraMap V B)
    (hu : ∀ x : V[X], algebraMap A U (algebraMap V[X] A x) =
      algebraMap (Polynomial (k)) U (x.map (residue V)))
    (hC : IsPullback (Spec.algebraMap B (L)) (Spec.algebraMap (k) (L)) (Spec.algebraMap V B) ι) :
    _root_.IsReduced (L) ∧ ∃ v : (L) →ₐ[k] (k), v (x₁) = 0 ∧
      (∀ u : (L) →ₐ[k] (k), u (x₁) = 0 → TwoBranches (RingHom.ker u.toRingHom)) ∧
      (Good (Spec.algebraMap (k) (L)) (rational v) → Good (r) y) := by
  let H := Localization.Away (quadraticCoordinate d D.s)
  have hz : algebraMap B (L) (algebraMap H B (algebraMap (NodeRing V d) H
      (quadraticCoordinate d X))) = x₁ := by
    rw [← IsScalarTower.algebraMap_apply (NodeRing V d) H B,
      show quadraticCoordinate d X = nodeX d + nodeY d from aeval_X _,hx,
      IsScalarTower.algebraMap_apply V[X] A B]
    exact parameter_eq hu
  obtain ⟨h,a,v,ho,hv,hh,hg⟩ := disc_centre T j y hy D w hw hb hC _ hz
  refine ⟨h,v,hv,?_,hg⟩
  intro u h₀
  obtain ⟨t,ht,ht'⟩ := hh u h₀
  let _ := T.lfp
  let _ : IsClosedImmersion (ι) := IsClosedImmersion.spec_of_surjective _ residue_surjective
  apply fibre_two_branches T j hj ι a u
  exact D.singular hd t _ ht ht' (T.geometricFibres (k) ι).nodal
end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
