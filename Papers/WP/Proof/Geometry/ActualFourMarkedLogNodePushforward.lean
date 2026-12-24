import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicNodeCycle

/-! The actual proper pushforward of the simultaneous logarithmic node cycle
is the actual closed point at zero in the original marked parameter line. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry
open WP.Geometry.GlobalFourMarked WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveZeroMarkedPoints

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

private theorem logNodeProjectedPoint_ground :
    affinePoint K 0 ≫ lineStructureMorphism K = 𝟙 _ := by
  change (Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : K)).toRingHom) ≫
    linePolynomialChart K false) ≫ lineStructureMorphism K = 𝟙 _
  rw [Category.assoc, linePolynomialChart_ground, ← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (Polynomial.aeval (0 : K)).commutes))

private instance logNodeProjectedPoint_closed : IsClosedImmersion (affinePoint K 0) := by
  let : IsProper (lineStructureMorphism K) := ProjectiveLineRigidity.lineStructure_proper K
  have : IsClosedImmersion (affinePoint K 0 ≫ lineStructureMorphism K) := by
    rw [logNodeProjectedPoint_ground]
    infer_instance
  exact IsClosedImmersion.of_comp (affinePoint K 0) (lineStructureMorphism K)

private instance logNodeProjectedPoint_finite :
    IsFinite (affinePoint K 0 ≫ lineStructureMorphism K) := by
  rw [logNodeProjectedPoint_ground]
  infer_instance

private theorem pushforwardFiniteFundamentalCycle_congr
    {S T : Scheme.{0}} (f g : S ⟶ T) [IsProper f] [IsProper g]
    (q r : S ⟶ Spec (CommRingCat.of K)) [IsFinite q] [IsFinite r]
    (hfg : f = g) (hqr : q = r) :
    actualProperCyclePushforward f (actualFiniteSchemeFundamentalCycle q) =
      actualProperCyclePushforward g (actualFiniteSchemeFundamentalCycle r) := by
  subst g
  subst r
  rfl

/-- Equality of the actual cycles, including their multiplicities at every point. -/
theorem globalFourMarkedLogNodeCycle_pushforward :
    letI : IsProper (projection K) := projection_proper K
    actualProperCyclePushforward (projection K) (globalFourMarkedLogNodeCycle K) =
      actualFiniteClosedSubschemeCycle (affinePoint K 0) (lineStructureMorphism K) := by
  let : IsProper (projection K) := projection_proper K
  have hGround : globalFourMarkedLogNode K ≫ (projection K ≫ lineStructureMorphism K) =
      affinePoint K 0 ≫ lineStructureMorphism K := by
    rw [← Category.assoc, globalFourMarkedLogNode_projection]
  unfold globalFourMarkedLogNodeCycle actualFiniteClosedSubschemeCycle
  rw [actualProperCyclePushforward_comp]
  exact pushforwardFiniteFundamentalCycle_congr K _ _ _ _
    (globalFourMarkedLogNode_projection K) hGround

end WP.Geometry.GlobalConormal
