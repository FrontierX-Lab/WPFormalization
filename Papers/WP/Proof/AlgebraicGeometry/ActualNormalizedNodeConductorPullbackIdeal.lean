import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentEtaleBranchNeighbourhood
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentCartierConductor

/-! The actual branch Cartier ideal is the pullback of the literal
normalized conductor ideal from the original finite normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.NodeAlgebra WP.Geometry.NodeBranchFinite WP.Geometry.Prestable
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem pullback_closedKer_eq_comap
    {D X Y Z : Scheme.{0}} {a : D ⟶ X} {b : D ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (H : IsPullback a b f g) [IsClosedImmersion g] :
    a.ker = g.ker.comap f := by
  rw [← H.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
  exact Scheme.IdealSheafData.ker_fst_of_isClosedImmersion g f

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K))
  {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))
  (A : Type) [CommRing A] [_root_.IsReduced A] [IsNoetherianRing A]
  (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
  (T : Type) [CommRing T] [Algebra A T] [Algebra.Etale A T]
  [Algebra (CoordinateRing K) T] [Algebra.Etale (CoordinateRing K) T]

private abbrev C (k : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e k))
private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j)
private abbrev E [LocallyOfFiniteType q] := actualGenericStalkNormalization_componentsIso e q
private abbrev jN [LocallyOfFiniteType q] := Sigma.ι (C e) j ≫ (E q e).inv
private abbrev d [LocallyOfFiniteType q] := pullback.fst (f (X := X)) (actualNodalSingularι q)
private abbrev eN := actualGenericNormalization_nodeChartToGlobal (K := K) A i T
private abbrev chart := Spec.map (CommRingCat.ofHom (algebraMap A T)) ≫ i

set_option maxHeartbeats 1600000 in
-- Strip off the exact component-coproduct isomorphism from the closed conductor pullback.
/-- The actual branch-divisor ideal on the chosen normalized component
is the genuine inverse image of the original global conductor ideal. -/
theorem actualNormalizedComponentConductor_ker_eq_comap_global [IsProper q] :
    (actualNormalizedComponentConductorι q e j).ker = (d q).ker.comap (jN q e j) := by
  let s := Sigma.ι (C e) j
  let c := d q
  let a := (E q e).hom
  let z := (E q e).inv
  let b := pullback.snd s (c ≫ a)
  have H₀ : IsPullback (actualNormalizedComponentConductorι q e j) b s (c ≫ a) :=
    IsPullback.of_hasPullback s (c ≫ a)
  have h₁ : (c ≫ a) ≫ z = c := by simp [a, z]
  have H : IsPullback (actualNormalizedComponentConductorι q e j) b (jN q e j) (d q) :=
    H₀.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (E q e).symm
      (by simp) (by simp)
      (by rw [Iso.refl_hom, Category.id_comp]; rfl)
      (by rw [Iso.refl_hom, Category.id_comp]; exact h₁)
  exact pullback_closedKer_eq_comap H

variable [LocallyOfFiniteType q] (h : chart A i T ≫ q =
  Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing K) T)) ≫ nodeGround K)

set_option maxHeartbeats 1600000 in
-- Compare the actual closed immersion with the corresponding genuine normalized node pullback.
include h in
omit [CharZero K] in
/-- The inverse image of the original global conductor on the genuine
affine normalized node is exactly the closed pair of branch origins. -/
theorem actualNormalizedNodeConductor_ker_eq_comap_global :
    (actualAffineEtaleNodeNormalizedConductorι (K := K) T).ker =
      (d q).ker.comap (eN (K := K) A i T) :=
  pullback_closedKer_eq_comap
    (actualGenericNormalization_nodeConductorChart_topIsPullback q A i T h)

end WP.AlgebraicGeometry.MarkedCurves
