import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPClosedPolygonPuncturedGraph
import Hatcher.Singular.LocalHomology
import Hatcher.Singular.RelativeIsomorphism
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-! The original skeletal relative class is identified with relative homology
at the actual center by the literal radial retraction of the punctured polygon. -/

noncomputable section

namespace WP.Topology.CanonicalOrientableEuler

open AlgebraicTopology CategoryTheory Hatcher.Relative
open LeanEval.Topology.ClassificationOfSurfaces

/-- The relative pair before omitting the actual original polygon center. -/
def actualWPClosedPolygonSkeletonPair (p : ℕ) : TopPair :=
  TopPair.ofSubset (X := TopCat.of (Model p 0)) (skeleton p 0)

/-- The ambient map is the identity and its subspace map is the actual
inclusion of the original marked skeleton into the punctured polygon. -/
def actualWPClosedPolygonSkeletonToLocalPair (p : ℕ) (hp : 1 ≤ p) :
    actualWPClosedPolygonSkeletonPair p ⟶
      puncturedPair (TopCat.of (Model p 0)) (actualClosedPolygonCenter p) :=
  TopPair.ofHom (𝟙 _) (TopCat.ofHom (actualClosedPolygonGraphInclusion p hp)) (by ext x; rfl)

private theorem actualWPClosedPolygonSkeletonInclusion_singularHomology_isIso
    (p : ℕ) (hp : 1 ≤ p) (n : ℕ) :
    let H := (singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)
    IsIso (H.map (TopCat.ofHom (actualClosedPolygonGraphInclusion p hp))) := by
  let H := (singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)
  let X := TopCat.of (skeleton p 0)
  let Y := TopCat.of (ActualClosedPuncturedPolygon p)
  let j : X ⟶ Y := TopCat.ofHom (actualClosedPolygonGraphInclusion p hp)
  let r : Y ⟶ X := TopCat.ofHom (actualClosedPolygonRadialRetraction p hp)
  have hjr : j ≫ r = 𝟙 X := by
    apply TopCat.ext
    intro x
    exact Subtype.ext (actualClosedPolygonRadial_keeps_graph p hp 1 x.val x.property)
  have hRad : TopCat.Homotopy (𝟙 Y) (r ≫ j) := actualClosedPolygonRadialHomotopy p hp
  have hrj : H.map (𝟙 Y) = H.map (r ≫ j) :=
    hRad.congr_homologyMap_singularChainComplexFunctor (AddCommGrpCat.of ℤ) n
  change IsIso (H.map j)
  refine ⟨⟨H.map r, ?_, ?_⟩⟩
  · rw [← H.map_comp, hjr, H.map_id]
  · rw [← H.map_comp, ← hrj, H.map_id]

/-- The ordered original skeletal class and the actual local class refer to
isomorphic integral relative homology objects in every degree. -/
theorem actualWPClosedPolygonSkeletonToLocal_homology_isIso
    (p : ℕ) (hp : 1 ≤ p) (n : ℕ) :
    IsIso ((homologyFunctor (AddCommGrpCat.of ℤ) n).map
      (actualWPClosedPolygonSkeletonToLocalPair p hp)) := by
  apply homologyMap_isIso_of_components
  · exact actualWPClosedPolygonSkeletonInclusion_singularHomology_isIso p hp
  · intro k
    change IsIso (((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).map
      (𝟙 (TopCat.of (Model p 0))))
    infer_instance

end WP.Topology.CanonicalOrientableEuler
