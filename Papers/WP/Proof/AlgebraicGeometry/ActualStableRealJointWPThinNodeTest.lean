import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinNodeRing

/-! A smooth algebra over the coefficients cannot be étale over the crossed origin. -/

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

theorem node_origin_test (β : N →+* ℂ) (hx : β (first a) = 0)
    (hy : β (second a) = 0) :
    ∃ (w : N →+* crossed) (r : R →+* thick), residue.comp w = β ∧
      w.comp (algebraMap R (N)) = projection.comp r ∧ r a = 0 ∧
      w (first a) = (0, 1, 0) ∧ w (second a) = (0, 0, 1) := by
  let u := β.comp (algebraMap R (N))
  let r := (algebraMap dual thick).comp ((algebraMap ℂ dual).comp u)
  have hr : r a = 0 := by
    have hu : u a = 0 := by
      change β (algebraMap R _ a) = 0
      rw [← coordinate_relation R a,map_mul]
      exact mul_eq_zero_of_left hx _
    simp [r,hu]
  obtain ⟨w,hw,h₁,h₂⟩ := node_map a (projection.comp r) (0, 1, 0) (0, 0, 1) (by
    rw [RingHom.comp_apply,hr,map_zero]
    exact TrivSqZeroExt.ext (by simp) (by simp))
  refine ⟨w,r,?_,hw,hr,h₁,h₂⟩
  apply same_node
  · rw [RingHom.comp_assoc,hw]
    rfl
  · rw [RingHom.comp_apply,h₁,hx]
    rfl
  rw [RingHom.comp_apply,h₂,hy]
  rfl

theorem node_obstruction {B : Type} [CommRing B] [Algebra (N) B] [Algebra R B]
    [IsScalarTower R (N) B] [Algebra.FormallySmooth (N) B] [Algebra.FormallySmooth R B]
    (v : B →+* ℂ) (hx : v (algebraMap (N) B (first a)) = 0)
    (hy : v (algebraMap (N) B (second a)) = 0) : False := by
  obtain ⟨w,r,hw,hc,hr,h₁,h₂⟩ := node_origin_test a (v.comp (algebraMap (N) B)) hx hy
  obtain ⟨u,hu,_⟩ := formal_extension w v residue (fun z => ⟨(z,0),rfl⟩) residue_nil hw
  obtain ⟨q,hq,hq'⟩ := formal_extension r u projection projection_onto projection_nil (by
    rw [IsScalarTower.algebraMap_eq R (N) B,← RingHom.comp_assoc,hu,hc])
  let t := q.comp (algebraMap (N) B)
  have ht : projection.comp t = w := by rw [← hu,← hq',RingHom.comp_assoc]
  apply incompatible_axes (t (first a)) (t (second a))
    ((DFunLike.congr_fun ht _).trans h₁) ((DFunLike.congr_fun ht _).trans h₂)
  rw [← map_mul,show first a * second a = _ from coordinate_relation R a]
  unfold t
  rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply R (N) B]
  exact (DFunLike.congr_fun hq a).trans hr

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
