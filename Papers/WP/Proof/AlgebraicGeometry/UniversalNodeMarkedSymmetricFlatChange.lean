import Papers.WP.Proof.AlgebraicGeometry.MarkedSymmetricAlgebraScalarChange
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeMarkedDualFlatComparison

/-! Flat base change of the symmetric algebra of the actual marked-node dual. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP.Geometry.NodeAlgebra
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type*} [CommRing B] (u v : B)

local instance markedSymmetricOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev D := Module.Dual (A u v) (MarkedNodeIdeal u v)

variable (S : Type*) [CommRing S] [Algebra (A u v) S] [Module.Flat (A u v) S]

private abbrev E := Module.Dual S (extendedMarkedNodeIdeal u v S)

/-- The original dual's symmetric algebra commutes with flat changes of the affine nodal chart. -/
def markedNodeSymmetricAlgebraFlatExtensionEquiv :
    S ⊗[A u v] SymmetricAlgebra (A u v) (D u v) ≃ₐ[S] SymmetricAlgebra S (E u v S) :=
  symmetricAlgebraScalarChange (markedNodeDualFlatExtensionEquiv u v S)

/-- The algebra isomorphism transports each degree-one generator by the original dual pairing. -/
theorem markedNodeSymmetricAlgebraFlatExtensionEquiv_tmul_ι (s : S) (F : D u v) :
    markedNodeSymmetricAlgebraFlatExtensionEquiv u v S
        (s ⊗ₜ[A u v] SymmetricAlgebra.ι (A u v) (D u v) F) =
      SymmetricAlgebra.ι S (E u v S) (markedNodeDualFlatExtensionEquiv u v S (s ⊗ₜ[A u v] F)) :=
  symmetricAlgebraScalarChange_tmul_ι _ s F

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
