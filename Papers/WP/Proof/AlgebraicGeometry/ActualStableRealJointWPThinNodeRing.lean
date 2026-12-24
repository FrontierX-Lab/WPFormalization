import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinNodeObstruction

/-! The infinitesimal lifting criterion applied to both transverse branches. -/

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

theorem formal_extension {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra.FormallySmooth R A]
    (s : R →+* B) (t : A →+* C) (p : B →+* C) (hp : Function.Surjective p)
    (hn : IsNilpotent (RingHom.ker p)) (he : p.comp s = t.comp (algebraMap R A)) :
    ∃ u : A →+* B, u.comp (algebraMap R A) = s ∧ p.comp u = t := by
  let _ := s.toAlgebra
  let _ := (p.comp s).toAlgebra
  let f : A →ₐ[R] C := { __ := t, commutes' := fun i => DFunLike.congr_fun he.symm i }
  let g : B →ₐ[R] C := { __ := p, commutes' := fun _ => rfl }
  let u := Algebra.FormallySmooth.liftOfSurjective f g hp hn
  exact ⟨u.toRingHom,RingHom.ext u.commutes,
    RingHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply f g hp hn)⟩

abbrev residue : crossed →+* ℂ := (TrivSqZeroExt.fstHom ℂ ℂ (ℂ × ℂ)).toRingHom

theorem residue_nil : IsNilpotent (RingHom.ker residue) := by
  apply ker_nil
  intro x hx y hy
  change x.fst = 0 at hx
  change y.fst = 0 at hy
  change x * y = 0
  exact TrivSqZeroExt.ext (by simp [hx]) (by simp [hx, hy])

variable {R : Type} [CommRing R] (a : R)
local notation "N" => NodeTensor.CoordinateRing R a

theorem node_map {B : Type} [CommRing B] (r : R →+* B) (x y : B) (he : x * y = r a) :
    ∃ f : N →+* B, f.comp (algebraMap R (N)) = r ∧ f (first a) = x ∧ f (second a) = y := by
  let _ := r.toAlgebra
  let f : N →ₐ[R] B :=
    Ideal.Quotient.liftₐ (equationIdeal R a) (Polynomial.aevalAeval x y) (by
      change equationIdeal R a ≤ RingHom.ker (Polynomial.aevalAeval x y).toRingHom
      rw [equationIdeal, Ideal.span_le]
      rintro _ ⟨rfl⟩
      change Polynomial.aevalAeval x y (NodeTensor.equation R a) = 0
      rw [NodeTensor.equation, map_sub, map_mul]
      simp [innerX, outerY, show x * y = algebraMap R B a from he])
  exact ⟨f.toRingHom,RingHom.ext f.commutes,
    Polynomial.aevalAeval_X x y,Polynomial.aevalAeval_Y x y⟩

theorem same_node {B : Type} [CommRing B] {f g : N →+* B}
    (hr : f.comp (algebraMap R (N)) = g.comp (algebraMap R (N)))
    (hx : f (first a) = g (first a)) (hy : f (second a) = g (second a)) : f = g := by
  let _ := (f.comp (algebraMap R (N))).toAlgebra
  let F : N →ₐ[R] B := { __ := f, commutes' := fun _ => rfl }
  let G : N →ₐ[R] B := { __ := g, commutes' := fun i => DFunLike.congr_fun hr.symm i }
  suffices F = G from congrArg AlgHom.toRingHom this
  apply Ideal.Quotient.algHom_ext
  apply (Polynomial.aevalAevalEquiv R B).symm.injective
  exact Prod.ext hx hy

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
