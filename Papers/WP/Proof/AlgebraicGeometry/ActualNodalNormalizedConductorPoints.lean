import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodeConductorRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualGenericNormalizationNodeConductorChart
import Papers.WP.Proof.AlgebraicGeometry.ActualGenericStalkNormalizationComponents
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! The original normalized conductor is the genuine finite reduced
scheme of branch points, including branches of original self-nodes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [qft : LocallyOfFiniteType q]

private local instance : Algebra (CoordinateRing K) K := (nodeResidue K).toRingHom.toAlgebra

set_option maxHeartbeats 2400000 in
-- Read the original normalization branches on the exact affine common node chart.
/-- The entire normalized conductor of the original nodal curve is
reduced, including both branches of every original self-node. -/
theorem actualNodalNormalizedConductor_isReduced (hNodal : AtWorstNodal q) :
    IsReduced (actualNodalNormalizedConductor q) := by
  apply +allowSynthFailures @AlgebraicGeometry.isReduced_of_isReduced_stalk
    (actualNodalNormalizedConductor q)
  intro w
  let f := (actualGenericStalkCoproductMap X).fromNormalization
  let g := actualNodalSingularι q
  let z := actualNodalNormalizedConductorMap q w
  have hz : z ∈ Set.range g := by
    refine ⟨pullback.snd f g w, ?_⟩
    exact congrArg (fun v : actualNodalNormalizedConductor q ⟶ X ↦ v w) pullback.condition.symm
  have hns : ¬ SmoothAt q z := by
    rwa [actualNodalSingularι_range] at hz
  obtain ⟨c⟩ := (hNodal z).resolve_left hns
  obtain ⟨V, hV, hVZ, _⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens))
    (show z ∈ (⊤ : X.Opens) from trivial)
  let A := Γ(X, V)
  let i := hV.fromSpec
  let _ : _root_.IsReduced A := inferInstanceAs (_root_.IsReduced Γ(X, V))
  let _ : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have hzi : z ∈ Set.range i := by
    change z ∈ Set.range hV.fromSpec
    rwa [hV.range_fromSpec]
  obtain ⟨c'⟩ := actualAffineNodeConductorChart_exists q i c hzi
  let T := c'.T
  let j := Spec.map (CommRingCat.ofHom (algebraMap A T)) ≫ i
  let e := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing K) T))
  let E := actualGenericNormalization_nodeConductorChartToGlobal q A i T c'.ground_square
  let H := actualGenericNormalization_nodeConductorChart_isPullback q A i T c'.ground_square
  let _ : Etale (Spec.map (CommRingCat.ofHom (algebraMap A T))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  let _ : Etale j := inferInstanceAs (Etale (Spec.map _ ≫ i))
  let _ : Etale E := MorphismProperty.of_isPullback (P := @Etale) H.flip inferInstance
  let _ : Etale e := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  let o := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing K) K))
  let _ : IsReduced (pullback e o) := by
    change IsReduced (pullback e (nodeOriginSection K))
    exact WP.AlgebraicGeometry.actualEtaleOverField_isReduced (pullback.snd e (nodeOriginSection K))
  let C := T ⊗[CoordinateRing K] K
  let _ : IsReduced (Spec (CommRingCat.of C)) :=
    isReduced_of_isOpenImmersion (pullbackSpecIso (CoordinateRing K) T K).inv
  let _ : _root_.IsReduced C := (affine_isReduced_iff (CommRingCat.of C)).mp inferInstance
  let _ : IsReduced (Spec (CommRingCat.of (C × C))) := inferInstance
  obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback H w c'.point c'.point_curve.symm
  exact hy ▸ WP.AlgebraicGeometry.actualReducedStalk_of_flatChart E y

variable [cz : CharZero K]

include q qft cz in
/-- The genuine original normalization is finite over the original
curve when the given component list is the actual irreducible list. -/
theorem actualGenericStalkNormalization_isFinite {n : ℕ}
    (e : Fin (n + 1) ≃ IrreducibleComponent X) :
    IsFinite (actualGenericStalkCoproductMap X).fromNormalization := by
  let E := actualGenericStalkNormalization_componentsIso e q
  let _ : IsFinite (actualReducedCurveComponentNormalizationMap e) :=
    actualReducedCurveComponentNormalizationMap_finite e q
  rw [← actualGenericStalkNormalization_componentsIso_over e q]
  exact inferInstanceAs (IsFinite (E.hom ≫ actualReducedCurveComponentNormalizationMap e))

include q qft cz in
/-- The actual original normalization is surjective. -/
theorem actualGenericStalkNormalization_surjective {n : ℕ}
    (e : Fin (n + 1) ≃ IrreducibleComponent X) :
    Surjective (actualGenericStalkCoproductMap X).fromNormalization := by
  let E := actualGenericStalkNormalization_componentsIso e q
  let _ : Surjective (actualReducedCurveComponentNormalizationMap e) :=
    actualReducedCurveComponentNormalizationMap_surjective e q
  rw [← actualGenericStalkNormalization_componentsIso_over e q]
  exact inferInstanceAs (Surjective (E.hom ≫ actualReducedCurveComponentNormalizationMap e))

/-- The actual normalized conductor has finitely many geometric
branches over the actual finite reduced singular scheme. -/
theorem actualNodalNormalizedConductor_finite {n : ℕ}
    (e : Fin (n + 1) ≃ IrreducibleComponent X)
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) :
    Finite ↥(actualNodalNormalizedConductor q) := by
  let f := (actualGenericStalkCoproductMap X).fromNormalization
  let g := actualNodalSingularι q
  let _ : Finite ↥(actualNodalSingularScheme q) := actualNodalSingularScheme_finite q hNodal hDim
  let _ : IsFinite f := actualGenericStalkNormalization_isFinite q e
  let p := pullback.snd f g
  let _ : IsFinite p := inferInstanceAs (IsFinite (pullback.snd f g))
  have h := p.finite_preimage (Set.finite_univ (α := ↥(actualNodalSingularScheme q)))
  rwa [Set.preimage_univ, Set.finite_univ_iff] at h

/-- The true normalized conductor is the coproduct of its actual
original rational branch points over an algebraically closed field. -/
theorem actualNodalNormalizedConductor_rationalPoints_isColimit [IsAlgClosed K] {n : ℕ}
    (e : Fin (n + 1) ≃ IrreducibleComponent X)
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) :
    ∃ points : ↥(actualNodalNormalizedConductor q) →
        (Spec (CommRingCat.of K) ⟶ actualNodalNormalizedConductor q),
      (∀ x, points x ≫ actualNodalNormalizedConductorMap q ≫ q = 𝟙 _) ∧
      Nonempty (IsColimit (Cofan.mk (actualNodalNormalizedConductor q) points)) := by
  let _ : IsReduced (actualNodalNormalizedConductor q) :=
    actualNodalNormalizedConductor_isReduced q hNodal
  let _ : Finite ↥(actualNodalNormalizedConductor q) :=
    actualNodalNormalizedConductor_finite q e hNodal hDim
  let _ : IsFinite (actualGenericStalkCoproductMap X).fromNormalization :=
    actualGenericStalkNormalization_isFinite q e
  let p := actualNodalNormalizedConductorMap q ≫ q
  let _ : LocallyOfFiniteType p := inferInstanceAs (LocallyOfFiniteType
    ((pullback.fst _ (actualNodalSingularι q) ≫
      (actualGenericStalkCoproductMap X).fromNormalization) ≫ q))
  exact ⟨finiteReducedScheme_rationalPoint p, finiteReducedScheme_rationalPoint_ground p,
    finiteReducedScheme_rationalPoints_isColimit p⟩

end WP.AlgebraicGeometry.MarkedCurves
