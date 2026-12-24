import Papers.WP.Proof.Geometry.Node.ProjectiveIntersectionComparison

/-! The scheme-theoretic intersection of the fixed two actual P¹ closed
subschemes is Spec K, with exactly the old common node and both projections. -/
noncomputable section
namespace WP.Geometry.NodeIntersection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ProjectiveNodeComponents
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
open scoped WP.Geometry.NodeIntersection

variable (K : Type*) [CommRing K] [IsDomain K]

def projectiveOrigin : Spec (CommRingCat.of K) ⟶ projectiveLine K :=
  originMorphism K ≫ lineChartEmbedding K

theorem projectiveOrigin_to_node (b : Bool) :
    projectiveOrigin K ≫ componentMorphism K b = nodeSection K := by
  simpa only [projectiveOrigin, Category.assoc, originMorphism, originMap] using lineOrigin_maps K b

def globalIntersectionSpecIso : GlobalIntersection K ≅ Spec (CommRingCat.of K) :=
  (comparisonIso K).symm ≪≫ affineIntersectionSpecIso K

theorem globalIntersectionSpecIso_inv_fst :
    (globalIntersectionSpecIso K).inv ≫
      pullback.fst (componentMorphism K false) (componentMorphism K true) = projectiveOrigin K := by
  change ((affineIntersectionSpecIso K).inv ≫ comparison K) ≫ _ = _
  rw [Category.assoc, comparison_fst, ← Category.assoc, affineIntersectionSpecIso_inv_fst]
  rfl

theorem globalIntersectionSpecIso_inv_snd :
    (globalIntersectionSpecIso K).inv ≫
      pullback.snd (componentMorphism K false) (componentMorphism K true) = projectiveOrigin K := by
  change ((affineIntersectionSpecIso K).inv ≫ comparison K) ≫ _ = _
  rw [Category.assoc, comparison_snd, ← Category.assoc, affineIntersectionSpecIso_inv_snd]
  rfl

theorem globalIntersectionSpecIso_inv_node :
    (globalIntersectionSpecIso K).inv ≫
      pullback.fst (componentMorphism K false) (componentMorphism K true) ≫
        componentMorphism K false = nodeSection K := by
  rw [← Category.assoc, globalIntersectionSpecIso_inv_fst, projectiveOrigin_to_node]

theorem global_isPullback :
    IsPullback (projectiveOrigin K) (projectiveOrigin K)
      (componentMorphism K false) (componentMorphism K true) := by
  apply IsPullback.of_iso_pullback
    (show CommSq (projectiveOrigin K) (projectiveOrigin K)
      (componentMorphism K false) (componentMorphism K true) from
        ⟨(projectiveOrigin_to_node K false).trans (projectiveOrigin_to_node K true).symm⟩)
      (globalIntersectionSpecIso K).symm
  · exact globalIntersectionSpecIso_inv_fst K
  · exact globalIntersectionSpecIso_inv_snd K

theorem globalIntersection_universal {T : Scheme} (u v : T ⟶ projectiveLine K)
    (h : u ≫ componentMorphism K false = v ≫ componentMorphism K true) :
    ∃! t : T ⟶ Spec (CommRingCat.of K),
      t ≫ projectiveOrigin K = u ∧ t ≫ projectiveOrigin K = v := by
  let H := global_isPullback K
  refine ⟨H.lift u v h, ⟨H.lift_fst u v h, H.lift_snd u v h⟩, ?_⟩
  intro t ht
  exact H.hom_ext (ht.1.trans (H.lift_fst u v h).symm)
    (ht.2.trans (H.lift_snd u v h).symm)

def complexIntersectionSpecIso : GlobalIntersection ℂ ≅ Spec (CommRingCat.of ℂ) :=
  globalIntersectionSpecIso ℂ

theorem complex_isPullback :
    IsPullback (projectiveOrigin ℂ) (projectiveOrigin ℂ)
      (componentMorphism ℂ false) (componentMorphism ℂ true) := global_isPullback ℂ

end WP.Geometry.NodeIntersection
