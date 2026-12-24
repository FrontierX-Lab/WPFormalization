import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinNodeCoordinates

/-! Limits on the affine node are detected by the two axes and the coefficient ring. -/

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

variable {R : Type} [CommRing R] {I : Type} {L : Filter I}
open scoped Polynomial.Bivariate

theorem point_limit_of_values {w : I → Point (Spec (CommRingCat.of R))}
    {x : Point (Spec (CommRingCat.of R))}
    (h : ∀ r, Tendsto (fun i => pull (w i) r) L (𝓝 (pull x r))) : PointLimit w L x := by
  intro s
  obtain ⟨r,rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv).surjective s
  have he : (fun i => pull (w i) r) = fun i =>
      complexPointEval (w i) ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) :=
    funext fun i => Smoothing.element (w i) r
  rw [← he,← Smoothing.element x r]
  exact h r

theorem adjoin_limit {B : Type} [CommRing B] (f : R[X] →+* B)
    {w : I → B →+* ℂ} {x : B →+* ℂ}
    (hc : ∀ r, Tendsto (fun i => w i (f (C r))) L (𝓝 (x (f (C r)))))
    (hx : Tendsto (fun i => w i (f Polynomial.X)) L (𝓝 (x (f Polynomial.X)))) (p : R[X]) :
    Tendsto (fun i => w i (f p)) L (𝓝 (x (f p))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial k r =>
    simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
    exact (hc r).mul (hx.pow k)

variable (a : R)
local notation "N" => NodeTensor.CoordinateRing R a

theorem node_limit {w : I → Point (Spec (CommRingCat.of (N)))}
    {x : Point (Spec (CommRingCat.of (N)))}
    (hc : PointLimit (fun i => w i ≫ relativeAffineNodeProjection a) L
      (x ≫ relativeAffineNodeProjection a))
    (hx : Tendsto (fun i => pull (w i) (first a)) L (𝓝 (pull x (first a))))
    (hy : Tendsto (fun i => pull (w i) (second a)) L (𝓝 (pull x (second a)))) :
    PointLimit w L x := by
  apply point_limit_of_values
  intro r
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective r
  let f := Ideal.Quotient.mk (equationIdeal R a)
  refine adjoin_limit f ?_ hy t
  intro p
  refine adjoin_limit (f.comp C) ?_ hx p
  intro b
  have h := value_tendsto hc b
  simp only [pull,Spec.preimage_comp,relativeAffineNodeProjection,Spec.preimage_map] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
