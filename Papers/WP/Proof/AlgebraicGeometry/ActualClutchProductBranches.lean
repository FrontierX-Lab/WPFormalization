import Papers.WP.Proof.AlgebraicGeometry.ActualTwoRationalPointsPinchNodeNeighbourhood
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedProperPatch

/-! Two affine smooth curves give the smooth disjoint source of a rational pinch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch

variable {K A B T : Type} [Field K] [CommRing A] [CommRing B] [CommRing T]
    [Algebra K A] [Algebra K B] [Algebra K T]

theorem product_smooth [SmoothOfRelativeDimension 1 (Spec.algebraMap K A)]
    [SmoothOfRelativeDimension 1 (Spec.algebraMap K B)] :
    SmoothOfRelativeDimension 1 (Spec.algebraMap K (A × B)) := by
  let i := Spec.map (CommRingCat.ofHom (RingHom.fst A B))
  let j := Spec.map (CommRingCat.ofHom (RingHom.snd A B))
  have : IsOpenImmersion i := by
    let := (RingHom.fst A B).toAlgebra
    exact IsOpenImmersion.of_isLocalization (1, 0)
  have : IsOpenImmersion j := by
    let := (RingHom.snd A B).toAlgebra
    exact IsOpenImmersion.of_isLocalization (0, 1)
  have h (x : Spec (CommRingCat.of (A × B))) : x ∈ Set.range i ∨ x ∈ Set.range j := by
    obtain ⟨z, rfl⟩ := (coprodSpec A B).homeomorph.surjective x
    obtain ⟨u | v, rfl⟩ := (coprodMk _ _).surjective z
    · rw [coprodMk_inl]
      exact Or.inl ⟨u, congrArg (fun m => m u) (coprodSpec_inl A B).symm⟩
    rw [coprodMk_inr]
    exact Or.inr ⟨v, congrArg (fun m => m v) (coprodSpec_inr A B).symm⟩
  apply IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension 1)
    (SepTree.pairCover i j h)
  intro b
  change Bool at b
  cases b
  · change SmoothOfRelativeDimension 1 (i ≫ Spec.algebraMap K (A × B))
    have he : i ≫ Spec.algebraMap K (A × B) = Spec.algebraMap K A := by
      unfold i Spec.algebraMap
      rw [← Spec.map_comp]
      rfl
    rw [he]
    infer_instance
  change SmoothOfRelativeDimension 1 (j ≫ Spec.algebraMap K (A × B))
  have he : j ≫ Spec.algebraMap K (A × B) = Spec.algebraMap K B := by
    unfold j Spec.algebraMap
    rw [← Spec.map_comp]
    rfl
  rw [he]
  infer_instance

theorem product_node (f : A →ₐ[K] K) (g : B →ₐ[K] K)
    [SmoothOfRelativeDimension 1 (Spec.algebraMap K A)]
    [SmoothOfRelativeDimension 1 (Spec.algebraMap K B)] :
    let l := actualSplitPinchLeft (D := B) f
    let r := actualSplitPinchRight (B := A) g
    Nonempty (NodeNeighbourhood (Spec.algebraMap K (l.equalizer r))
      (Spec.map (CommRingCat.ofHom (actualPinchOriginResidue l r).toRingHom)
        (IsLocalRing.closedPoint K))) := by
  let : SmoothOfRelativeDimension 1 (Spec.algebraMap K (A × B)) := product_smooth
  let : Smooth (Spec.algebraMap K (A × B)) := SmoothOfRelativeDimension.smooth 1 _
  let : Algebra.FiniteType K (A × B) := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (show LocallyOfFiniteType (Spec.algebraMap K (A × B)) from inferInstance))
  exact actualTwoRationalPointsPinch_nodeNeighbourhood _ _
    (actualPinchSplitBranchResidues_ne f g)

end WP.AlgebraicGeometry.MarkedCurves.Clutch
