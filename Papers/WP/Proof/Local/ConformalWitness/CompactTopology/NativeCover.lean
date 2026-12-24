import Papers.WP.Proof.Local.ConformalWitness.Compact.FiniteGluing
import Papers.WP.Proof.Local.T0.PSLActionGeometry
import Mathlib.Topology.Covering.Quotient

/-! The original effective-PSL quotient has its native Hausdorff topology
and actual covering projection. These facts reuse the existing proper action;
no uninhabited quotient-geometry interface is introduced. -/

noncomputable section

open Set Topology
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.CompactTopology

open WP.V5.Local WP.V5.Local.Representation

/-- This is the existing canonical properly-discontinuous action on the
literal deck group, not a new geometric specification. -/
theorem deck_properlyDiscontinuous (Gamma : SurfaceGroup) :
    ProperlyDiscontinuousSMul (Deck Gamma) ℍ := inferInstance

/-- Hausdorff separation uses the original orbit quotient topology. -/
theorem native_t2Space (Gamma : SurfaceGroup) : T2Space (OrbitSurface Gamma) :=
  inferInstanceAs (T2Space (MulAction.orbitRel.Quotient (Deck Gamma) ℍ))

/-- Freeness is derived from the normal discrete and torsion-free conditions
on the same actual PSL subgroup. -/
theorem projection_isQuotientCoveringMap (Gamma : SurfaceGroup) :
    IsQuotientCoveringMap (projection Gamma) (Deck Gamma) := by
  let := WP.V5.Local.UniformPrimitiveProof.free_psl_of_discrete_torsionFree
    Gamma.val.group Gamma.property.2
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem projection_isCoveringMap (Gamma : SurfaceGroup) :
    IsCoveringMap (projection Gamma) :=
  (projection_isQuotientCoveringMap Gamma).isCoveringMap

theorem projection_isLocalHomeomorph (Gamma : SurfaceGroup) :
    IsLocalHomeomorph (projection Gamma) :=
  (projection_isCoveringMap Gamma).isLocalHomeomorph

end WP.V5.Local.ConformalWitness.CompactTopology
