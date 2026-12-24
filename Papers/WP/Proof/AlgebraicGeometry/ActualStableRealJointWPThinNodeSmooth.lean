import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinNodeTest

/-! The crossed origin is singular after any affine étale coordinate changes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet

open Smoothing Forget.Fibre.Jet Polynomial PencilSlice

variable {R : Type} [CommRing R] (a : R)
local notation "N" => NodeTensor.CoordinateRing R a

theorem affine_node_test {S : Scheme.{0}} [IsAffine S] {B : CommRingCat.{0}}
    (v : Spec (CommRingCat.of R) ⟶ S) [Etale v]
    (n : Spec B ⟶ Spec (CommRingCat.of (N))) [Etale n]
    (hs : Smooth (n ≫ relativeAffineNodeProjection a ≫ v))
    (m : Point (Spec B)) (hx : pull (m ≫ n) (first a) = 0)
    (hy : pull (m ≫ n) (second a) = 0) : False := by
  let i := v ≫ S.isoSpec.hom
  let h := n ≫ relativeAffineNodeProjection a ≫ i
  let _ : Algebra Γ(S, ⊤) R := (pull i).toAlgebra
  let _ : Algebra (N) B := (pull n).toAlgebra
  let _ : Algebra R B := ((pull n).comp (algebraMap R (N))).toAlgebra
  let _ : Algebra Γ(S, ⊤) B := (pull h).toAlgebra
  let _ : IsScalarTower R (N) B := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsScalarTower Γ(S, ⊤) R B := by
    apply IsScalarTower.of_algebraMap_eq'
    change pull h = _
    unfold h pull
    rw [Spec.preimage_comp,Spec.preimage_comp,relativeAffineNodeProjection,Spec.preimage_map]
    rfl
  let _ : Algebra.Etale Γ(S, ⊤) R :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp
      (show Etale (Spec.map (Spec.preimage i)) from by
        rw [Spec.map_preimage]
        unfold i
        infer_instance))
  let _ : Algebra.Etale (N) B :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp
      (show Etale (Spec.map (Spec.preimage n)) from by rw [Spec.map_preimage]; infer_instance))
  have hh : Smooth h := by
    unfold h i
    rw [← Category.assoc,← Category.assoc,Category.assoc n (relativeAffineNodeProjection a) v]
    infer_instance
  let _ : Algebra.Smooth Γ(S, ⊤) B :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp
      (show Smooth (Spec.map (Spec.preimage h)) from by rw [Spec.map_preimage]; exact hh))
  let _ : Algebra.FormallySmooth R B := Algebra.FormallySmooth.of_restrictScalars Γ(S, ⊤) R B
  rw [pull,Spec.preimage_comp] at hx hy
  exact node_obstruction a (pull m) hx hy

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
