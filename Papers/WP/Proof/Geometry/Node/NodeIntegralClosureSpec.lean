import Papers.WP.Proof.Geometry.Node.NodeBranchNormalStalks
import Papers.WP.Proof.Geometry.Node.NodeNormalizationEmbedding

/-! The canonical integral-closure spectrum and its map to the node are
identified with the unchanged finite proper branch morphism. -/
noncomputable section
namespace WP.Geometry.NodeNormalization
open Polynomial NodeAlgebra NodeBranchFinite AlgebraicGeometry CategoryTheory
open scoped WP.Geometry.NodeBranchFinite WP.Geometry.NodeNormalization

variable (K : Type*) [Field K]

abbrev ClosureRing := integralClosure (CoordinateRing K) (FractionRing (CoordinateRing K))

def canonicalClosureMorphism : Spec (CommRingCat.of (ClosureRing K)) ⟶
    Spec (CommRingCat.of (CoordinateRing K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing K) (ClosureRing K)))

def branchClosureSpecIso : Spec (CommRingCat.of (BranchProduct K)) ≅
    Spec (CommRingCat.of (ClosureRing K)) :=
  Scheme.Spec.mapIso (integralClosureEquiv K).symm.toRingEquiv.toCommRingCatIso.op

theorem branchClosureSpecIso_hom_comp :
    (branchClosureSpecIso K).hom ≫ canonicalClosureMorphism K = branchMorphism K := by
  change Spec.map (CommRingCat.ofHom (integralClosureEquiv K).symm.toRingHom) ≫ _ = _
  rw [canonicalClosureMorphism, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact (integralClosureEquiv K).symm.commutes

theorem canonicalClosureMorphism_eq :
    canonicalClosureMorphism K = (branchClosureSpecIso K).inv ≫ branchMorphism K := by
  rw [← branchClosureSpecIso_hom_comp K, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

theorem canonicalClosureMorphism_finite : IsFinite (canonicalClosureMorphism K) := by
  rw [canonicalClosureMorphism_eq]
  let := branchMorphism_finite K
  infer_instance

theorem canonicalClosureMorphism_proper : IsProper (canonicalClosureMorphism K) := by
  let := canonicalClosureMorphism_finite K
  infer_instance

theorem closure_stalk_normal (p : Spec (CommRingCat.of (ClosureRing K))) :
    IsDomain ((Spec (CommRingCat.of (ClosureRing K))).presheaf.stalk p) ∧
      IsIntegrallyClosed ((Spec (CommRingCat.of (ClosureRing K))).presheaf.stalk p) := by
  have hn := branch_stalk_normal K ((branchClosureSpecIso K).inv p)
  let := hn.1
  let := hn.2
  let e := (asIso ((branchClosureSpecIso K).inv.stalkMap p)).commRingCatIsoToRingEquiv
  exact ⟨MulEquiv.isDomain _ e.symm.toMulEquiv, IsIntegrallyClosed.of_equiv e⟩

theorem complexCanonicalClosureMorphism_finite : IsFinite (canonicalClosureMorphism ℂ) :=
  canonicalClosureMorphism_finite ℂ

theorem complexCanonicalClosureMorphism_proper : IsProper (canonicalClosureMorphism ℂ) :=
  canonicalClosureMorphism_proper ℂ

end WP.Geometry.NodeNormalization
