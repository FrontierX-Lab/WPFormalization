import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPClosedPolygonCharacteristicLocal
import Hatcher.Singular.RelativeSimplexFundamentalClass
import Hatcher.Singular.StandardSimplexDisk

/-! The ordered integral two-simplex is transported through the original
complex polygon characteristic cell to its marked local class. -/

noncomputable section

namespace WP.Topology.CanonicalOrientableEuler

open CategoryTheory Hatcher.Relative Hatcher.Simplex
open LeanEval.Topology.ClassificationOfSurfaces Metric Set

private abbrev E := EuclideanSpace ℝ (Fin 2)

/-- This is the original complex orientation, using the same ordered
`(1, I)` coordinates as the original marked attachment. -/
def actualWPClosedPolygonStandardDiskPairIso :
    standardDiskPair 2 ≅ actualWPClosedPolygonCharacteristicPair := by
  let L := Complex.orthonormalBasisOneI.repr
  have hDisk : closedBall (0 : ℂ) 1 = L.toHomeomorph ⁻¹' closedBall (0 : E) 1 := by
    ext z
    simp only [mem_closedBall, dist_zero_right, mem_preimage]
    change ‖z‖ ≤ 1 ↔ ‖L z‖ ≤ 1
    rw [L.norm_map]
  have hBoundary : sphere (0 : ℂ) 1 = L.toHomeomorph ⁻¹' sphere (0 : E) 1 := by
    ext z
    simp only [mem_sphere, dist_zero_right, mem_preimage]
    change ‖z‖ = 1 ↔ ‖L z‖ = 1
    rw [L.norm_map]
  let d : (TopCat.disk.{0} 2 : Type) ≃ₜ Complex.ClosedUnitDisc :=
    Homeomorph.ulift.trans (L.toHomeomorph.sets hDisk).symm
  let c : (TopCat.diskBoundary.{0} 2 : Type) ≃ₜ sphere (0 : ℂ) 1 :=
    Homeomorph.ulift.trans (L.toHomeomorph.sets hBoundary).symm
  let e : (sphere (0 : ℂ) 1) ≃ₜ {z : Complex.ClosedUnitDisc // ‖z.val‖ = 1} :=
    { toFun := fun z => ⟨⟨z.val, sphere_subset_closedBall z.property⟩,
        mem_sphere_zero_iff_norm.mp z.property⟩
      invFun := fun z => ⟨z.val.val, mem_sphere_zero_iff_norm.mpr z.property⟩
      left_inv := fun z => Subtype.ext rfl
      right_inv := fun z => Subtype.ext (Subtype.ext rfl)
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact MorphismProperty.Arrow.isoMk (TopCat.isoOfHomeo (c.trans e)) (TopCat.isoOfHomeo d)
    (by ext z; rfl)

/-- The forward disk map uses literally the original ordered isometry. -/
theorem actualWPClosedPolygonStandardDiskPairIso_apply (z : TopCat.disk.{0} 2) :
    (TopPair.Hom.fst actualWPClosedPolygonStandardDiskPairIso.hom z).val =
      Complex.orthonormalBasisOneI.repr.symm z.down.val :=
  rfl

/-- The ordered source relative two-simplex gives the actual integral
class of the characteristic disk in the original skeletal pair. -/
def actualWPClosedPolygonOrientedSkeletonClass (p : ℕ) (hp : 1 ≤ p) :
    AddCommGrpCat.of ℤ ⟶
      (homologyFunctor (AddCommGrpCat.of ℤ) 2).obj (actualWPClosedPolygonSkeletonPair p) :=
  let H := homologyFunctor (AddCommGrpCat.of ℤ) 2
  let e := (standardSimplexPairIsoDiskPair 2).trans actualWPClosedPolygonStandardDiskPairIso
  relativeSimplexFundamentalClass (AddCommGrpCat.of ℤ) 2 ≫
    (H.mapIso e).hom ≫
    H.map (actualWPClosedPolygonCharacteristicToSkeletonPair p hp)

theorem actualWPClosedPolygonOrientedSkeletonClass_isIso (p : ℕ) (hp : 1 ≤ p) :
    IsIso (actualWPClosedPolygonOrientedSkeletonClass p hp) := by
  let := relativeSimplexFundamentalClass_isIso (AddCommGrpCat.of ℤ) 2
  let := actualWPClosedPolygonCharacteristicToSkeleton_homology_isIso p hp 2
  unfold actualWPClosedPolygonOrientedSkeletonClass
  infer_instance

/-- The same integral class computed in the actual point complement. -/
def actualWPClosedPolygonOrientedLocalClass (p : ℕ) (hp : 1 ≤ p) :
    AddCommGrpCat.of ℤ ⟶
      (homologyFunctor (AddCommGrpCat.of ℤ) 2).obj
        (puncturedPair (TopCat.of (Model p 0)) (actualClosedPolygonCenter p)) :=
  actualWPClosedPolygonOrientedSkeletonClass p hp ≫
    (homologyFunctor (AddCommGrpCat.of ℤ) 2).map (actualWPClosedPolygonSkeletonToLocalPair p hp)

theorem actualWPClosedPolygonOrientedLocalClass_isIso (p : ℕ) (hp : 1 ≤ p) :
    IsIso (actualWPClosedPolygonOrientedLocalClass p hp) := by
  let := actualWPClosedPolygonOrientedSkeletonClass_isIso p hp
  let := actualWPClosedPolygonSkeletonToLocal_homology_isIso p hp 2
  unfold actualWPClosedPolygonOrientedLocalClass
  infer_instance

end WP.Topology.CanonicalOrientableEuler
