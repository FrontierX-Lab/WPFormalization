import Papers.WP.Proof.Geometry.Node.NodeRelativeNormalizationIso

/-! The actual generic branch map is Mathlib's toNormalization under the
proved iso. The existing relative-normalization universal property is then
transported to the actual polynomial branch spectrum. -/
noncomputable section
namespace WP.Geometry.NodeNormalization
open Polynomial NodeAlgebra NodeBranchFinite AlgebraicGeometry CategoryTheory
open scoped WP.Geometry.NodeBranchFinite WP.Geometry.NodeNormalization

universe u
variable (K : Type u) [Field K]

def totalToBranchesMorphism : Spec (CommRingCat.of (FractionRing (CoordinateRing K))) ⟶
    Spec (CommRingCat.of (BranchProduct K)) :=
  Spec.map (CommRingCat.ofHom (branchTotalQuotientEmbedding K))

theorem totalToBranches_normalizationIso :
    totalToBranchesMorphism K ≫ (relativeNormalizationIso K).hom =
      (totalQuotientMorphism K).toNormalization := by
  have ht : (totalQuotientMorphism K).toNormalization =
      (Spec (CommRingCat.of (FractionRing (CoordinateRing K)))).toSpecΓ ≫
        gammaValSpecMorphism K ≫
          normalizationTopChart K := by
    apply (cancel_epi (Spec (CommRingCat.of (FractionRing (CoordinateRing K)))).topIso.hom).mp
    calc
      _ = (⊤ : (Spec (CommRingCat.of (FractionRing (CoordinateRing K)))).Opens).toSpecΓ ≫
          gammaValSpecMorphism K ≫
            normalizationTopChart K :=
        (totalQuotientMorphism K).ι_toNormalization (normalizationTop K)
      _ = _ := by rw [Scheme.Opens.toSpecΓ_top]; rfl
  rw [ht]
  change Spec.map (CommRingCat.ofHom (branchTotalQuotientEmbedding K)) ≫
    (Spec.map (CommRingCat.ofHom (gammaBranchEquiv K).toRingHom) ≫ normalizationTopChart K) = _
  change _ = (Spec (CommRingCat.of (FractionRing (CoordinateRing K)))).isoSpec.hom ≫ _
  dsimp only [gammaValSpecMorphism]
  rw [Scheme.isoSpec_Spec_hom, ← Category.assoc, ← Spec.map_comp,
    ← Category.assoc, ← Spec.map_comp]
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact gammaBranchEquiv_ambient K

theorem totalToBranches_structure :
    totalToBranchesMorphism K ≫ branchMorphism K = totalQuotientMorphism K := by
  rw [← relativeNormalizationIso_hom_from K, ← Category.assoc,
    totalToBranches_normalizationIso, Scheme.Hom.toNormalization_fromNormalization]

variable {T : Scheme.{u}}
variable (f₁ : Spec (CommRingCat.of (FractionRing (CoordinateRing K))) ⟶ T)
variable (f₂ : T ⟶ Spec (CommRingCat.of (CoordinateRing K))) [IsIntegralHom f₂]
variable (H : totalQuotientMorphism K = f₁ ≫ f₂)

def normalizationDescOnBranches : Spec (CommRingCat.of (BranchProduct K)) ⟶ T :=
  (relativeNormalizationIso K).hom ≫
    (totalQuotientMorphism K).normalizationDesc f₁ f₂ H

theorem totalToBranches_desc :
    totalToBranchesMorphism K ≫ normalizationDescOnBranches K f₁ f₂ H = f₁ := by
  rw [normalizationDescOnBranches, ← Category.assoc, totalToBranches_normalizationIso]
  exact (totalQuotientMorphism K).toNormalization_normalizationDesc f₁ f₂ H

theorem normalizationDesc_structure :
    normalizationDescOnBranches K f₁ f₂ H ≫ f₂ = branchMorphism K := by
  rw [normalizationDescOnBranches, Category.assoc,
    Scheme.Hom.normalizationDesc_comp, relativeNormalizationIso_hom_from]

theorem normalizationDesc_unique
    (v : Spec (CommRingCat.of (BranchProduct K)) ⟶ T)
    (hv₁ : totalToBranchesMorphism K ≫ v = f₁) (hv₂ : v ≫ f₂ = branchMorphism K) :
    v = normalizationDescOnBranches K f₁ f₂ H := by
  have he := Scheme.Hom.normalization.hom_ext (totalQuotientMorphism K)
    ((relativeNormalizationIso K).inv ≫ v)
    ((relativeNormalizationIso K).inv ≫ normalizationDescOnBranches K f₁ f₂ H) f₂
    (by
      rw [← totalToBranches_normalizationIso K]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [hv₁, totalToBranches_desc])
    (by rw [Category.assoc, hv₂, ← fromNormalization_eq])
    (by rw [Category.assoc, normalizationDesc_structure, ← fromNormalization_eq])
  have he' := congrArg (fun z => (relativeNormalizationIso K).hom ≫ z) he
  simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] using he'

include H in
theorem normalization_universal :
    ∃! v : Spec (CommRingCat.of (BranchProduct K)) ⟶ T,
      totalToBranchesMorphism K ≫ v = f₁ ∧ v ≫ f₂ = branchMorphism K :=
  ⟨normalizationDescOnBranches K f₁ f₂ H,
    ⟨totalToBranches_desc K f₁ f₂ H, normalizationDesc_structure K f₁ f₂ H⟩,
    fun v hv => normalizationDesc_unique K f₁ f₂ H v hv.1 hv.2⟩

end WP.Geometry.NodeNormalization
