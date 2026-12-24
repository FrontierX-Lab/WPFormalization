import Papers.WP.Proof.AlgebraicGeometry.ActualBranchNormalizedFactors

/-! The normalization of a reduced finite algebra is the product of the field normalizations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open scoped nonZeroDivisors TensorProduct
open TensorProduct Polynomial

variable {R C Q : Type} [CommRing R] [CommRing C] [CommRing Q] [Algebra R Q]
    [Algebra R C] [Algebra C Q] [IsScalarTower R C Q] [IsIntegralClosure C R Q]

theorem normalization_product [IsArtinianRing Q] [_root_.IsReduced Q]
    [∀ p : MaximalSpectrum Q, Module.Finite R (integralClosure R (Q ⧸ p.asIdeal))] :
    Nonempty (C ≃ₐ[R] ∀ p : MaximalSpectrum Q, integralClosure R (Q ⧸ p.asIdeal)) := by
  let I := MaximalSpectrum Q
  let P (p : I) := integralClosure R (Q ⧸ p.asIdeal)
  let g := IsScalarTower.toAlgHom R C Q
  let e := (IsArtinianRing.equivPi Q).restrictScalars R
  let f (p : I) := (Ideal.Quotient.mkₐ R p.asIdeal).comp g
  let u : C →ₐ[R] ∀ p : I, P p :=
    AlgHom.pi fun p => (f p).codRestrict (P p) fun c =>
      (IsIntegralClosure.isIntegral R Q c).map (f p)
  let v : (∀ p : I, P p) →ₐ[R] (∀ p : I, Q ⧸ p.asIdeal) :=
    AlgHom.pi fun p => (P p).val.comp (Pi.evalAlgHom R (fun i => ↥(P i)) p)
  have hu (c : C) : v (u c) = e (g c) := by
    funext p
    exact (IsArtinianRing.equivPi_apply Q (g c) p).symm
  refine ⟨AlgEquiv.ofBijective u ⟨?_, ?_⟩⟩
  · intro c d h
    apply IsIntegralClosure.algebraMap_injective C R Q
    apply e.injective
    exact (hu c).symm.trans ((congrArg v h).trans (hu d))
  · intro x
    have hx : _root_.IsIntegral R (e.symm (v x)) :=
      ((_root_.IsIntegral.of_finite R x).map v).map e.symm
    obtain ⟨c, hc⟩ := (IsIntegralClosure.isIntegral_iff (A := C)).mp hx
    change g c = _ at hc
    have he : v (u c) = v x := by rw [hu, hc, e.apply_symm_apply]
    exact ⟨c, funext fun p => Subtype.ext (congrFun he p)⟩

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
