import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothRationalBranchChart
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalEtaleAdicCompletion
import Papers.WP.Proof.AlgebraicGeometry.ActualPinchSplitNodeCompletion
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalCompletionNodeNeighbourhood
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoRationalPointsPinchAlgebra

/-! Identifying two original rational points on the actual smooth affine normalization
gives a genuine common étale chart of the contracted point and the split nodal origin. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra

namespace WP.AlgebraicGeometry

private abbrev ground (K T : Type) [Field K] [CommRing T] [Algebra K T] :=
  Spec.map (CommRingCat.ofHom (algebraMap K T))

private theorem finiteType_of_parameter {K T : Type} [Field K] [CommRing T] [Algebra K T]
    (u : Polynomial K →ₐ[K] T) (h : u.toRingHom.Etale) : Algebra.FiniteType K T := by
  have hFt : u.toRingHom.FiniteType := by
    let _ : Algebra (Polynomial K) T := u.toRingHom.toAlgebra
    let _ : Algebra.FinitePresentation (Polynomial K) T :=
      (RingHom.Etale.iff_flat_and_formallyUnramified.mp h).2.2
    exact inferInstanceAs (Algebra.FiniteType (Polynomial K) T)
  have he : u.toRingHom.comp (algebraMap K (Polynomial K)) = algebraMap K T :=
    RingHom.ext fun k => u.commutes k
  rw [← RingHom.finiteType_algebraMap, ← he]
  exact hFt.comp (RingHom.finiteType_algebraMap.mpr inferInstance)

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]

set_option maxRecDepth 4500 in
set_option maxHeartbeats 5500000 in
-- Compare the original retained branches and the split standard node through the same lift.
/-- The original affine pinching of two distinct rational points on a smooth affine curve has
a genuine nodal neighborhood at its common point. The two points may lie on the same component. -/
theorem actualTwoRationalPointsPinch_nodeNeighbourhood (f g : B →ₐ[K] K) (hfg : f ≠ g)
    [Algebra.FiniteType K B] [SmoothOfRelativeDimension 1 (ground K B)] :
    Nonempty (NodeNeighbourhood (ground K (f.equalizer g))
      (Spec.map (CommRingCat.ofHom (actualPinchOriginResidue f g).toRingHom)
        (IsLocalRing.closedPoint K))) := by
  obtain ⟨T₀, _, _, a₀, v₀, r₀, ha₀, hv₀, h₀, h₀v⟩ := actualSmoothRationalBranchChart_exists f
  obtain ⟨T₁, _, _, a₁, v₁, r₁, ha₁, hv₁, h₁, h₁v⟩ := actualSmoothRationalBranchChart_exists g
  subst f g
  let _ : Algebra.FiniteType K T₀ := finiteType_of_parameter v₀ hv₀
  let _ : Algebra.FiniteType K T₁ := finiteType_of_parameter v₁ hv₁
  let _ : Algebra.FiniteType K (T₀ × T₁) := Algebra.FiniteType.prod
  let _ : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  let _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom a₀.toRingHom)) := ha₀
  let _ : IsOpenImmersion (Spec.map (CommRingCat.ofHom a₁.toRingHom)) := ha₁
  have ha₀c : Function.Bijective (actualPinchBranchCompletionMap a₀ r₀) :=
    actualRationalEtaleAdicCompletion_bijective a₀ r₀ inferInstance
  have ha₁c : Function.Bijective (actualPinchBranchCompletionMap a₁ r₁) :=
    actualRationalEtaleAdicCompletion_bijective a₁ r₁ inferInstance
  have hv₀c : Function.Bijective (actualPinchBranchCompletionMap v₀ r₀) :=
    actualRationalEtaleAdicCompletion_bijective v₀ r₀ (HasRingHomProperty.Spec_iff.mpr hv₀)
  have hv₁c : Function.Bijective (actualPinchBranchCompletionMap v₁ r₁) :=
    actualRationalEtaleAdicCompletion_bijective v₁ r₁ (HasRingHomProperty.Spec_iff.mpr hv₁)
  let lhs := actualSplitPinchLeft (D := T₁) r₀
  let rhs := actualSplitPinchRight (B := T₀) r₁
  let _ : Algebra.FiniteType K (lhs.equalizer rhs) := twoRationalPointsPinch_finiteType lhs rhs
    (actualPinchSplitBranchResidues_ne r₀ r₁)
  let _ : Algebra.FiniteType K ((r₀.comp a₀).equalizer (r₁.comp a₁)) :=
    twoRationalPointsPinch_finiteType _ _ hfg
  let _ : IsNoetherianRing ((r₀.comp a₀).equalizer (r₁.comp a₁)) :=
    Algebra.FiniteType.isNoetherianRing K _
  let T := lhs.equalizer rhs
  let U := (r₀.comp a₀).equalizer (r₁.comp a₁)
  let q : T →ₐ[K] K := actualPinchOriginResidue lhs rhs
  let a : U →ₐ[K] T := actualTwoRationalPointsPinchMap (a₀.prod a₁) lhs rhs
  obtain ⟨b, hb, hbc⟩ := actualPinchSplitNodeCompletion_exists r₀ r₁ v₀ v₁ h₀v h₁v hv₀c hv₁c
  have haComp := actualTwoRationalPointsPinchCompletionMap_splitBranches_bijective
    a₀ a₁ r₀ r₁ hfg ha₀c ha₁c
  have hac := actualTwoRationalPointsPinchOrigin_completionMap_bijective (a₀.prod a₁) lhs rhs haComp
  have hOrigin : q.comp a = actualPinchOriginResidue (r₀.comp a₀) (r₁.comp a₁) := by
    apply DFunLike.ext
    intro x
    rfl
  have hNode := actualRationalCompletion_nodeNeighbourhood a b q hac hbc hb
  change Nonempty (NodeNeighbourhood (ground K U)
    (Spec.map (CommRingCat.ofHom (q.comp a).toRingHom) (IsLocalRing.closedPoint K))) at hNode
  rw [hOrigin] at hNode
  exact hNode

end WP.AlgebraicGeometry
