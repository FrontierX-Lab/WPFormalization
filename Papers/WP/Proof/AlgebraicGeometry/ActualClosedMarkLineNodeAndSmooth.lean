import Papers.WP.Proof.AlgebraicGeometry.ActualClosedMarkLineCommonEtale
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIdealCanonicalLine
import Papers.WP.Proof.AlgebraicGeometry.RegularPrincipalIdealCanonicalLine
import Mathlib.Algebra.Polynomial.RingDivision

/-! The genuine smooth and nodal model coordinates supply the actual marking line locally. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
open WP.Geometry.NodeAlgebra

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X]
  (σ : Y ⟶ X) [IsClosedImmersion σ] (U : X.affineOpens)

private abbrev R := Γ(X, U.val)
private abbrev I := σ.ker.ideal U

variable {B A S : Type} [CommRing B] [IsNoetherianRing B] [CommRing A] [CommRing S]
  [Algebra B A] [Algebra B S] [IsNoetherianRing S]

private abbrev lineNeighbourhood (y : Y) :=
  ∃ V : X.affineOpens, V ≤ U ∧ σ y ∈ V.val ∧
    Nonempty (IdealDualCoefficientCokernel (I σ V) ≃ₗ[R V ⧸ I σ V] R V ⧸ I σ V)

variable (f : R U →+* A) (hf : f.Flat) (p : A →ₐ[B] B) (q : S →ₐ[B] B)
  (j : A →ₐ[B] S) (hj : j.toRingHom.Etale)
  (hI : (I σ U).map f = RingHom.ker p.toRingHom) (hp : q.comp j = p)
  (t : Spec (CommRingCat.of B)) (y : Y) (hy : σ y ∈ U.val)
  (ht : U.property.fromSpec (Spec.map (CommRingCat.ofHom (p.toRingHom.comp f)) t) = σ y)

include hf hj hI hp hy ht in
/-- On the original relative line, its actual evaluation ideal supplies the
original marking line via a common étale affine chart. -/
theorem actualClosedMarkLine_neighbourhoodOfCommonSmoothLine
    (b : B) (k : Polynomial B →ₐ[B] S) (hk : k.toRingHom.Etale) (hMark : q.comp k = Polynomial.aeval b) :
    lineNeighbourhood σ U y := by
  let p₀ : Polynomial B →ₐ[B] B := Polynomial.aeval b
  let x := Polynomial.X - Polynomial.C b
  have hKer : RingHom.ker p₀.toRingHom = Ideal.span {x} := by
    ext z
    change Polynomial.eval b z = 0 ↔ z ∈ Ideal.span {Polynomial.X - Polynomial.C b}
    rw [Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
  have hx : x ∈ nonZeroDivisorsRight (Polynomial B) :=
    ((mem_nonZeroDivisors_iff').mp (Polynomial.monic_X_sub_C b).mem_nonZeroDivisors).2
  let e := regularPrincipalIdealCanonicalLine (RingHom.ker p₀.toRingHom) x hKer hx
  let : Module.FinitePresentation (Polynomial B) (RingHom.ker p₀.toRingHom) :=
    Module.finitePresentation_of_finite _ _
  exact actualClosedMarkLine_neighbourhoodOfCommonEtale σ U f hf p p₀ q j k hj hk hI hp hMark e t y hy ht

local instance markingLineStandardNodeCommRing (u v : B) : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

include hf hj hI hp hy ht in
/-- On the actual standard node, its exact marked ideal supplies the original
marking line via the common étale affine chart. -/
theorem actualClosedMarkLine_neighbourhoodOfCommonNode
    (u v : B) (k : OriginalRing u v →ₐ[B] S) (hk : k.toRingHom.Etale) (hMark : q.comp k = originalMark u v) :
    lineNeighbourhood σ U y := by
  let : IsNoetherianRing (OriginalRing u v) :=
    inferInstanceAs (IsNoetherianRing (NodeTensor.CoordinateRing B (u * v)))
  let : Module.FinitePresentation (OriginalRing u v) (MarkedNodeIdeal u v) :=
    Module.finitePresentation_of_finite _ _
  exact actualClosedMarkLine_neighbourhoodOfCommonEtale σ U f hf p (originalMark u v) q j k hj hk hI hp hMark
    (markedNodeIdealCanonicalLine u v) t y hy ht

end WP.AlgebraicGeometry.MarkedCurves
