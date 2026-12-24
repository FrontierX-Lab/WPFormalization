import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceNodeSpan
/-! The generic trace criterion for a finite cover of the actual split node chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra
open NodeLaurent Polynomial IntegralCover

variable {P L B : Type} [CommRing P] [CommRing L] [CommRing B]
    [Algebra P L] [Algebra L B] [Free L B] [Module.Finite L B]

theorem quadratic_extension {A : Type} [CommRing A] [Algebra P A]
    [Algebra (L ⊗[P] A) B] [IsScalarTower L (L ⊗[P] A) B]
    [Algebra.FormallyUnramified (L ⊗[P] A) B]
    (x y : A) (s d : P) (hs : algebraMap P A s = x + y)
    (hd : algebraMap P A d = x * y) (hx : Submodule.span P ({1, x} : Set A) = ⊤) :
    Clears L (algebraMap (L ⊗[P] A) B (1 ⊗ₜ[P] (x - y))) := by
  let j := algebraMap (L ⊗[P] A) B
  have e (r : P) :
      algebraMap L B (algebraMap P L r) = j (1 ⊗ₜ[P] algebraMap P A r) := by
    rw [IsScalarTower.algebraMap_apply L (L ⊗[P] A) B,Algebra.algebraMap_eq_smul_one (R := P)
      (A := A),← smul_tmul,Algebra.smul_def,mul_one]
    rfl
  have he := e s
  have hd' := e d
  rw [hs,tmul_add,map_add] at he
  rw [hd,← one_mul (1 : L),← Algebra.TensorProduct.tmul_mul_tmul,map_mul] at hd'
  rw [tmul_sub,map_sub]
  exact quadratic_clears he hd' (span_extension x hx)

theorem node_cover {R : Type} [CommRing R] (d : R)
    [Algebra R P] [Algebra P (NodeRing R d)] [IsScalarTower R P (NodeRing R d)]
    [Algebra (L ⊗[P] NodeRing R d) B] [IsScalarTower L (L ⊗[P] NodeRing R d) B]
    [Algebra.FormallyUnramified (L ⊗[P] NodeRing R d) B]
    (s : P) (hs : algebraMap P (NodeRing R d) s = nodeX d + nodeY d) :
    Clears L (algebraMap (L ⊗[P] NodeRing R d) B (1 ⊗ₜ[P] (nodeX d - nodeY d))) := by
  apply quadratic_extension _ _ s (algebraMap R P d) hs _ (node_span d P s hs)
  rw [← IsScalarTower.algebraMap_apply R P (NodeRing R d),node_product]

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
