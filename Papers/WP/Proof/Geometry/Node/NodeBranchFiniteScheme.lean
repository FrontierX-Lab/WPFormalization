import Papers.WP.Proof.Geometry.Node.NodeBranchOriginPoints
import Papers.WP.Proof.Geometry.Node.NodeBranchLocalizations
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! The actual finite proper morphism from the polynomial branch product
spectrum to the node spectrum, its branch/origin maps and localized maps.
This does not identify a universal normalization. -/
noncomputable section
namespace WP.Geometry.NodeBranchFinite
open Polynomial NodeAlgebra AlgebraicGeometry CategoryTheory

variable (K : Type*) [CommRing K] [IsDomain K]

def branchMorphism : Spec (CommRingCat.of (BranchProduct K)) ⟶
    Spec (CommRingCat.of (CoordinateRing K)) :=
  Spec.map (CommRingCat.ofHom (branchInclusion K).toRingHom)

theorem branchMorphism_finite : IsFinite (branchMorphism K) :=
  (IsFinite.SpecMap_iff _).mpr (branch_ringHomFinite K)

theorem branchMorphism_proper : IsProper (branchMorphism K) := by
  let := branchMorphism_finite K
  infer_instance

def leftBranchMorphism : Spec (CommRingCat.of K[X]) ⟶
    Spec (CommRingCat.of (BranchProduct K)) :=
  Spec.map (CommRingCat.ofHom (RingHom.fst K[X] K[X]))

def rightBranchMorphism : Spec (CommRingCat.of K[X]) ⟶
    Spec (CommRingCat.of (BranchProduct K)) :=
  Spec.map (CommRingCat.ofHom (RingHom.snd K[X] K[X]))

theorem leftBranchMorphism_comp : leftBranchMorphism K ≫ branchMorphism K =
    Spec.map (CommRingCat.ofHom (leftBranch K).toRingHom) := by
  rw [leftBranchMorphism, branchMorphism, ← Spec.map_comp]
  rfl

theorem rightBranchMorphism_comp : rightBranchMorphism K ≫ branchMorphism K =
    Spec.map (CommRingCat.ofHom (rightBranch K).toRingHom) := by
  rw [rightBranchMorphism, branchMorphism, ← Spec.map_comp]
  rfl

def leftOriginMorphism : Spec (CommRingCat.of K) ⟶
    Spec (CommRingCat.of (BranchProduct K)) :=
  Spec.map (CommRingCat.ofHom (leftOriginHom K).toRingHom)

def rightOriginMorphism : Spec (CommRingCat.of K) ⟶
    Spec (CommRingCat.of (BranchProduct K)) :=
  Spec.map (CommRingCat.ofHom (rightOriginHom K).toRingHom)

theorem leftOriginMorphism_comp : leftOriginMorphism K ≫ branchMorphism K =
    Spec.map (CommRingCat.ofHom (nodeResidue K).toRingHom) := by
  rw [leftOriginMorphism, branchMorphism, ← Spec.map_comp]
  rfl

theorem rightOriginMorphism_comp : rightOriginMorphism K ≫ branchMorphism K =
    Spec.map (CommRingCat.ofHom (nodeResidue K).toRingHom) := by
  rw [rightOriginMorphism, branchMorphism, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact rightOrigin_inclusion K

def xLocalizedSpecIso :
    Spec (CommRingCat.of (Localization.Away (branchInclusion K (xClass K)))) ≅
      Spec (CommRingCat.of (Localization.Away (xClass K))) :=
  Scheme.Spec.mapIso (xLocalizationEquiv K).toCommRingCatIso.op

def yLocalizedSpecIso :
    Spec (CommRingCat.of (Localization.Away (branchInclusion K (yClass K)))) ≅
      Spec (CommRingCat.of (Localization.Away (yClass K))) :=
  Scheme.Spec.mapIso (yLocalizationEquiv K).toCommRingCatIso.op

theorem xLocalizedSpecIso_hom : (xLocalizedSpecIso K).hom =
    Spec.map (CommRingCat.ofHom (localizedInclusion K (xClass K))) := rfl

theorem yLocalizedSpecIso_hom : (yLocalizedSpecIso K).hom =
    Spec.map (CommRingCat.ofHom (localizedInclusion K (yClass K))) := rfl

theorem complexBranchMorphism_finite : IsFinite (branchMorphism ℂ) := branchMorphism_finite ℂ

theorem complexBranchMorphism_proper : IsProper (branchMorphism ℂ) := branchMorphism_proper ℂ

end WP.Geometry.NodeBranchFinite
