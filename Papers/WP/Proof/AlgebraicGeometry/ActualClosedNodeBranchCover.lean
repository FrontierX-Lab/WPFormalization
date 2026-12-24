import Papers.WP.Proof.AlgebraicGeometry.ActualUnramifiedPrincipalStalk
import Papers.WP.Proof.Geometry.GeometricNodalCurveFamilies
import Papers.WP.Proof.Geometry.Node.NodeBranchCartesian
import Papers.WP.Proof.Geometry.Node.NodeBranchOriginPoints
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-! The two actual closed affine branch maps cover the original node,
and their pullbacks to an étale node chart have integral stalks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry
open WP.Geometry.NodeIntersection WP.Geometry.NodeBranchFinite WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K : Type) [Field K]

private theorem actualNode_leftBranch_surjective : Function.Surjective (leftMap K).hom :=
  fun s => ⟨diagonalElement K s, congrArg Prod.fst (branchInclusion_diagonal K s)⟩

private theorem actualNode_rightBranch_surjective : Function.Surjective (rightMap K).hom :=
  fun s => ⟨diagonalElement K s, congrArg Prod.snd (branchInclusion_diagonal K s)⟩

instance actualNode_leftBranch_isClosedImmersion : IsClosedImmersion (affineLeft K) :=
  IsClosedImmersion.spec_of_surjective _ (actualNode_leftBranch_surjective K)

instance actualNode_rightBranch_isClosedImmersion : IsClosedImmersion (affineRight K) :=
  IsClosedImmersion.spec_of_surjective _ (actualNode_rightBranch_surjective K)

private theorem actualNode_leftRange : Set.range (affineLeft K) =
    PrimeSpectrum.zeroLocus (RingHom.ker (leftMap K).hom) :=
  range_comap_of_surjective _ _ (actualNode_leftBranch_surjective K)

private theorem actualNode_rightRange : Set.range (affineRight K) =
    PrimeSpectrum.zeroLocus (RingHom.ker (rightMap K).hom) :=
  range_comap_of_surjective _ _ (actualNode_rightBranch_surjective K)

/-- The two original branch maps are a closed cover of the original affine node. -/
theorem actualNode_branchCover :
    Set.range (affineLeft K) ∪ Set.range (affineRight K) = Set.univ := by
  have h : RingHom.ker (leftMap K).hom ⊓ RingHom.ker (rightMap K).hom = ⊥ := by
    apply le_antisymm _ bot_le
    intro s hs
    rw [Ideal.mem_bot]
    apply branchInclusion_injective K
    apply Prod.ext
    · exact (RingHom.mem_ker.mp hs.1).trans ((leftMap K).hom.map_zero).symm
    · exact (RingHom.mem_ker.mp hs.2).trans ((rightMap K).hom.map_zero).symm
  rw [actualNode_leftRange, actualNode_rightRange, ← PrimeSpectrum.zeroLocus_inf, h,
    PrimeSpectrum.zeroLocus_bot]

private theorem component_of_irreducible_closed_cover {A : Type} [TopologicalSpace A]
    (Z W : Set A) (hZ : IsIrreducible Z) (hZc : IsClosed Z) (hWc : IsClosed W)
    (hcover : Z ∪ W = Set.univ) (hproper : ¬ Z ⊆ W) : Z ∈ irreducibleComponents A := by
  refine ⟨hZ, fun V hV hZV => ?_⟩
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp hV.2 Z W hZc hWc
    (hcover.symm ▸ Set.subset_univ _) with h | h
  · exact h
  · exact (hproper (hZV.trans h)).elim

/-- The two original closed branch ranges are irreducible components of
the node scheme. -/
theorem actualNode_branchRanges_mem_irreducibleComponents :
    Set.range (affineLeft K) ∈ irreducibleComponents (NodeModel K) ∧
      Set.range (affineRight K) ∈ irreducibleComponents (NodeModel K) := by
  let generic : Spec (CommRingCat.of (Polynomial K)) := ⟨⊥, inferInstance⟩
  have hL : ¬ Set.range (affineLeft K) ⊆ Set.range (affineRight K) := by
    intro h
    have hm := h (Set.mem_range_self (f := affineLeft K) generic)
    rw [actualNode_rightRange] at hm
    have hx : NodeAlgebra.xClass K ∈ RingHom.ker (rightMap K).hom :=
      NodeAlgebra.rightBranch_xClass K
    have hz := hm hx
    change NodeAlgebra.leftBranch K (NodeAlgebra.xClass K) ∈ (⊥ : Ideal (Polynomial K)) at hz
    rw [NodeAlgebra.leftBranch_xClass] at hz
    exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hz)
  have hR : ¬ Set.range (affineRight K) ⊆ Set.range (affineLeft K) := by
    intro h
    have hm := h (Set.mem_range_self (f := affineRight K) generic)
    rw [actualNode_leftRange] at hm
    have hx : NodeAlgebra.yClass K ∈ RingHom.ker (leftMap K).hom :=
      NodeAlgebra.leftBranch_yClass K
    have hz := hm hx
    change NodeAlgebra.rightBranch K (NodeAlgebra.yClass K) ∈ (⊥ : Ideal (Polynomial K)) at hz
    rw [NodeAlgebra.rightBranch_yClass] at hz
    exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hz)
  have hIrred (j : Spec (CommRingCat.of (Polynomial K)) ⟶ NodeModel K) :
      IsIrreducible (Set.range j) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ _).image j j.continuous.continuousOn
  exact ⟨component_of_irreducible_closed_cover _ _ (hIrred _)
      (affineLeft K).isClosedEmbedding.isClosed_range
      (affineRight K).isClosedEmbedding.isClosed_range (actualNode_branchCover K) hL,
    component_of_irreducible_closed_cover _ _ (hIrred _)
      (affineRight K).isClosedEmbedding.isClosed_range
      (affineLeft K).isClosedEmbedding.isClosed_range
      (by rw [Set.union_comm]; exact actualNode_branchCover K) hR⟩

/-- The closed cover remains the two literal branch pullbacks on any
base change of the original affine node. -/
theorem actualNode_cartesianBranchCover {U : Scheme.{0}} (u : U ⟶ NodeModel K) :
    Set.range (pullback.fst u (affineLeft K)) ∪ Set.range (pullback.fst u (affineRight K)) =
      Set.univ := by
  rw [Scheme.Pullback.range_fst, Scheme.Pullback.range_fst, ← Set.preimage_union,
    actualNode_branchCover K, Set.preimage_univ]

/-- Both actual node branch pullbacks in an étale chart are locally integral. -/
theorem actualNode_cartesianBranchStalks_isDomain {U : Scheme.{0}} (u : U ⟶ NodeModel K)
    [Etale u] :
    (∀ x : ↥(pullback u (affineLeft K)), IsDomain ((pullback u (affineLeft K)).presheaf.stalk x)) ∧
      (∀ x : ↥(pullback u (affineRight K)),
        IsDomain ((pullback u (affineRight K)).presheaf.stalk x)) :=
  ⟨actualEtale_affineLineStalk_isDomain (pullback.snd u (affineLeft K)),
    actualEtale_affineLineStalk_isDomain (pullback.snd u (affineRight K))⟩

end WP.AlgebraicGeometry.MarkedCurves
