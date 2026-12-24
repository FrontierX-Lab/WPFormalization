import Papers.WP.Proof.Geometry.ActualFourMarkedIntrinsicCommonZeroIdeal

/-! The common zero scheme of the two actual stable logarithmic sections
is the original finite node, with its scheme multiplicity and proper degree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry WP.Geometry.GlobalFourMarked
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveZeroMarkedPoints

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

private abbrev ground := projection K ≫ lineStructureMorphism K
private abbrev node := globalFourMarkedLogNode K

private theorem nodeKernel_finite : IsFinite ((node K).ker.subschemeι ≫ ground K) := by
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @IsFinite) (node K).toImage _).mp
  rw [← Category.assoc]
  exact (node K).toImage_imageι.symm ▸ (inferInstance : IsFinite (node K ≫ ground K))

private theorem nodeCycle_eq_kernel :
    letI : IsFinite ((node K).ker.subschemeι ≫ ground K) := nodeKernel_finite K
    globalFourMarkedLogNodeCycle K =
      actualFiniteClosedSubschemeCycle (node K).ker.subschemeι (ground K) := by
  let p := ground K
  let j := (node K).ker.subschemeι
  let : IsFinite (j ≫ p) := nodeKernel_finite K
  let e := (node K).toImage
  let : IsIso e := inferInstanceAs (IsIso (node K).toImage)
  have he : e ≫ j = node K := (node K).toImage_imageι
  have hFundamental : actualFiniteSchemeFundamentalCycle (e ≫ j ≫ p) =
      actualFiniteSchemeFundamentalCycle (node K ≫ p) := by
    ext x
    rfl
  have hImage : actualProperCyclePushforward e
      (actualFiniteSchemeFundamentalCycle (e ≫ j ≫ p)) =
      actualFiniteSchemeFundamentalCycle (j ≫ p) := by
    have hsurj : Function.Surjective e := (TopCat.homeoOfIso (asIso e.base)).surjective
    ext y
    rw [actualFiniteSchemeFundamentalCycle_open_restrict (j ≫ p) e y]
    exact Function.locallyFinsuppWithin.restrict_eqOn (actualFiniteSchemeFundamentalCycle (j ≫ p))
      (Set.subset_univ (Set.range e)) (hsurj y)
  have push_congr {X Y : Scheme.{0}} (f g : X ⟶ Y) [IsProper f] [IsProper g] (h : f = g) :
      actualProperCyclePushforward f = actualProperCyclePushforward g := by
    subst g
    rfl
  change actualProperCyclePushforward (node K) (actualFiniteSchemeFundamentalCycle (node K ≫ p)) =
    actualProperCyclePushforward j (actualFiniteSchemeFundamentalCycle (j ≫ p))
  rw [← hFundamental, ← hImage, actualProperCyclePushforward_comp, push_congr _ _ he]

private theorem intrinsicIdeal_eq_node :
    actualFourMarkedIntrinsicCommonZeroIdeal K = (node K).ker :=
  (actualFourMarkedIntrinsicCommonZeroIdeal_eq K).trans
    (originalFourMarkedLogarithmicCommonZeroIdeal_eq K)

private theorem intrinsicCut_finite :
    IsFinite ((actualFourMarkedIntrinsicCommonZeroIdeal K).subschemeι ≫ ground K) := by
  rw [intrinsicIdeal_eq_node]
  exact nodeKernel_finite K

/-- The actual common zero subscheme of the two stable logarithmic sections
carries the finite cycle given by its own local scheme lengths. -/
def actualFourMarkedIntrinsicLogarithmicCycle : AlgebraicCycle (Total K) ℤ :=
  let : IsFinite ((actualFourMarkedIntrinsicCommonZeroIdeal K).subschemeι ≫ ground K) :=
    intrinsicCut_finite K
  actualFiniteClosedSubschemeCycle (actualFourMarkedIntrinsicCommonZeroIdeal K).subschemeι
    (ground K)

/-- The original stable logarithmic equations give the original node cycle
including its scheme multiplicity. -/
theorem actualFourMarkedIntrinsicLogarithmicCycle_eq_node :
    actualFourMarkedIntrinsicLogarithmicCycle K = globalFourMarkedLogNodeCycle K := by
  let p := ground K
  have hCycle (I J : (Total K).IdealSheafData) [IsFinite (I.subschemeι ≫ p)]
      [IsFinite (J.subschemeι ≫ p)] (h : I = J) :
      actualFiniteClosedSubschemeCycle I.subschemeι p =
        actualFiniteClosedSubschemeCycle J.subschemeι p := by
    subst J
    rfl
  let := intrinsicCut_finite K
  let := nodeKernel_finite K
  exact (hCycle (actualFourMarkedIntrinsicCommonZeroIdeal K) (node K).ker
    (intrinsicIdeal_eq_node K)).trans (nodeCycle_eq_kernel K).symm

/-- The proper pushforward of the actual intrinsic cut has degree one on
the original four-marked parameter curve. -/
theorem actualFourMarkedIntrinsicLogarithmicCycle_projection_degree :
    letI : IsProper (projection K) := projection_proper K
    letI : IsProper (lineStructureMorphism K) := ProjectiveLineRigidity.lineStructure_proper K
    actualProperCycleDegree (lineStructureMorphism K)
      (actualProperCyclePushforward (projection K)
        (actualFourMarkedIntrinsicLogarithmicCycle K)) = 1 := by
  rw [actualFourMarkedIntrinsicLogarithmicCycle_eq_node]
  exact globalFourMarkedLogNodeCycle_projection_degree K

end WP.Geometry.GlobalConormal
